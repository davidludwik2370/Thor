import ThorShipPlan
import ThorShipStore
import ThorFrontHistory

namespace ThorShipInput
open ThorShipPlan (Action)
open ThorFrontDiscovery (Image Entry)
open ThorShipReads (run World Value chain)
abbrev Job := ThorShipReads.Task

-- The launcher has already split argv from the program's arguments.
-- Only request fields that affect discovery are interpreted here.
structure Request where
  action : Action
  host : String × String
  flags : List String
  collections : List (String × String)
  overlays : List Entry
  deriving DecidableEq, Repr

def targets (r : Request) := r.flags.filter (·.startsWith "-target:")
def config (r : Request) : Option Image := do
  let target ← match targets r with
    | [] => some r.host
    | [flag] => match ((flag.drop 8).toString.splitOn "_") with
      | [os,arch] => if os.isEmpty || arch.isEmpty then none else some (os,arch)
      | _ => none
    | _ => none
  let testing := r.action == .test || r.flags.contains "-build-mode:test"
  return ⟨[],r.overlays,r.collections,target.1,target.2,testing⟩

theorem defaultTarget {r} (h : targets r = []) :
    (config r).map (fun i => (i.system,i.arch)) = some r.host := by simp [config,h]

theorem conflict {r a b more} (h : targets r = a::b::more) : config r = none := by
  simp [config,h]

theorem policy {r img} (ok : config r = some img) :
    img.testing = (r.action == .test || r.flags.contains "-build-mode:test") ∧
    img.collections = r.collections ∧ img.overlay = r.overlays := by
  simp [config] at ok
  grind

def collect (next : α → Job β) : List α → Job (List β)
  | [] => .done []
  | x::xs => ThorShipReads.bind (next x) fun y =>
    ThorShipReads.bind (collect next xs) fun ys => .done (y::ys)

theorem gather (w) (f : α → Job β) (xs) :
    run w (collect f xs) = xs.mapM (fun x => run w (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [collect,chain,List.mapM_cons]
    cases run w (f x) with
    | none => rfl
    | some y =>
      simp only [Option.bind_some,chain,ih,run]
      cases xs.mapM (fun x => run w (f x)) <;> rfl

def load (dir file : String) : Job Entry :=
  .ask (.file dir file) fun
    | .data b => .done ⟨dir,file,b⟩
    | _ => .fail

def directory (useName : String → Bool) (path : String) : Job (List Entry) :=
  .ask (.binding path) fun
    | .resolved d => .ask (.listing d) fun
      | .members names =>
        let files := names.filter useName
        if files.Nodup then collect (load d) (ThorFrontDiscovery.ordered files (· ≤ ·)) else .fail
      | _ => .fail
    | _ => .fail

theorem bytes {w d n e} : run w (load d n) = some e ↔
    e.dir = d ∧ e.name = n ∧ w (.file d n) = some (.data e.raw) := by
  cases e
  cases h : w (.file d n) with
  | none => simp [load,run,h]
  | some v =>
    cases v <;> simp [load,run,h] <;> grind

theorem listing {w path select xs} (ok : run w (directory select path) = some xs) :
    ∃ d ns, w (.binding path) = some (.resolved d) ∧ w (.listing d) = some (.members ns) ∧
      ∀ e, e ∈ xs ↔ e.dir = d ∧ e.name ∈ ns ∧ select e.name = true ∧
        w (.file d e.name) = some (.data e.raw) := by
  simp [directory,run,Option.bind_eq_some_iff] at ok
  obtain ⟨v,hv,h⟩ := ok
  cases v with
  | resolved dir =>
    simp [run,Option.bind_eq_some_iff] at h
    obtain ⟨v,a,b⟩ := h
    cases v with
    | members ns =>
      simp only at b
      split at b
      · rw [gather] at b
        refine ⟨dir,ns,hv,a,fun e => ?_⟩
        rw [ThorFrontPackage.image b e]
        simp [bytes, (ThorFrontDiscovery.reordered _ _).mem_iff]
        grind
      · contradiction
    | _ => contradiction
  | _ => contradiction

def support (file : String) := ThorFrontDiscovery.sourceName file &&
  !file.endsWith "_test.odin" && !file.endsWith "_test.thor"

-- Physical reads are issued against the finite roots available to this
-- invocation. Discovery determines which headers actually contribute edges.
def snapshot (r : Request) (dirs : List (String × Bool)) : Job Image :=
  match config r with
  | none => .fail
  | some img =>
    ThorShipReads.bind (collect (fun (path,shared) =>
      directory (if shared then support else ThorFrontDiscovery.sourceName) path) dirs) fun rows =>
      let input := {img with disk := rows.flatten}
      if ThorFrontDiscovery.valid input then .done input else .fail

theorem membership {r dirs w img} (ok : run w (snapshot r dirs) = some img) :
    img.overlay = r.overlays ∧ img.collections = r.collections ∧
    img.testing = (r.action == .test || r.flags.contains "-build-mode:test") ∧
    (∀ e, e ∈ img.disk ↔ ∃ path shared xs, (path,shared) ∈ dirs ∧
      run w (directory (if shared then support else ThorFrontDiscovery.sourceName) path) =
        some xs ∧ e ∈ xs) := by
  unfold snapshot at ok
  cases h : config r with
  | none => simp [h,run] at ok
  | some cfg =>
    rw [h] at ok
    simp only [chain,gather,Option.bind_eq_some_iff] at ok
    obtain ⟨rows,hr,good⟩ := ok
    split at good
    · cases good
      obtain ⟨t,c,o⟩ := policy h
      refine ⟨o,c,t,fun e => ?_⟩
      simp only [List.mem_flatten,ThorFrontPackage.image hr,Prod.exists]
      grind
    · contradiction

theorem closure {r dirs w img root n packages} (ok : run w (snapshot r dirs) = some img)
    (walk : ThorFrontWalk.discover (ThorFrontDiscovery.graph img) root n = some packages) :
    packages.Nodup ∧ (∀ p, p ∈ packages ↔ ThorFrontWalk.Reached (ThorFrontDiscovery.graph img) root p) ∧
    ∀ e ∈ r.overlays, e ∈ ThorFrontDiscovery.files img ∧
      ∀ d ∈ ThorFrontDiscovery.files img, d.key = e.key → d ∈ r.overlays := by
  obtain ⟨nd,_,all⟩ := ThorFrontWalk.exactDirs walk
  rw [← (membership ok).1]
  exact ⟨nd,all,fun _ h => ThorFrontDiscovery.replacement h⟩

end ThorShipInput
