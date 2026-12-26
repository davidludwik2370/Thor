import ThorShipInput

/- The launcher supplies the effective directory names and an argv vector.
   Derive discovery and conditional declaration inputs from that one vector.
   A flag without modeled behavior has its own unsupported outcome. -/
namespace ThorC1Input
open ThorFrontDiscovery (Image Entry)
open ThorFrontFiles (Flags)
open ThorShipInput (Request config targets)
set_option maxHeartbeats 1800000

def define (s : String) : Option (String × Bool) := do
  let [key,v] := (s.drop 8).toString.splitOn "=" | none
  guard (!key.isEmpty && (v == "true" || v == "false") && s == "-define:" ++ key ++ "=" ++ v)
  return (key, v == "true")

def flags : List String → Option Flags
  | [] => some []
  | x::xs => do
    let tail ← flags xs
    if x.startsWith "-target:" || x == "-build-mode:test" then return tail
    let pair ← define x
    return pair::tail

-- Reverse lookup selects the last spelling, even when an earlier flag
-- has the same value and the uses have different defaults.
def lookup (key : String) (xs : List String) :=
  xs.reverse.findSome? fun x =>
    if x.startsWith "-target:" || x == "-build-mode:test" then none
    else (define x).bind fun p => if p.1 == key then some p.2 else none

theorem spelling {x k b} (ok : define x = some (k,b)) :
    k ≠ "" ∧ x = "-define:" ++ k ++ "=" ++ (if b then "true" else "false") := by
  unfold define at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    grind
  · contradiction

-- Keep each occurrence, including repeated equal definitions. Membership
-- alone would allow the same argv item to supply two configuration rows.
def encode (f : String × Bool) :=
  "-define:" ++ f.1 ++ "=" ++ (if f.2 then "true" else "false")

theorem provenance {xs ys} (ok : flags xs = some ys) :
    (ys.map encode).Sublist xs ∧ ∀ f ∈ ys, f.1 ≠ "" := by
  induction xs generalizing ys with
  | nil => simp [flags] at ok; subst ys; simp
  | cons x xs ih =>
    simp only [flags,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨rest,run,more⟩ := ok
    obtain ⟨seen,valid⟩ := ih run
    split at more
    · cases more; exact ⟨seen.cons x,valid⟩
    · obtain ⟨⟨k,b⟩,d,e⟩ := Option.bind_eq_some_iff.mp more
      cases e
      obtain ⟨key,eq⟩ := spelling d
      change x = encode (k,b) at eq
      rw [eq]
      refine ⟨seen.cons_cons _,?_⟩
      intro f mem
      rcases List.mem_cons.mp mem with rfl | hit
      · exact key
      · exact valid f hit

theorem exact {xs ys} (ok : flags xs = some ys) (k : String) :
    ys.reverse.lookup k = lookup k xs := by
  induction xs generalizing ys with
  | nil => simp [flags] at ok; subst ys; rfl
  | cons x xs ih =>
    simp only [flags,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨rest,run,more⟩ := ok
    have recLookup := ih run
    unfold lookup at recLookup ⊢
    rw [List.reverse_cons,List.findSome?_append,← recLookup]
    split at more
    · rename_i skip
      cases more
      simp at skip
      simp [skip]
    · rename_i keep
      obtain ⟨⟨j,b⟩,d,e⟩ := Option.bind_eq_some_iff.mp more
      cases e
      simp at keep
      simp [List.lookup_append,d,keep.1,keep.2,List.lookup_cons]
      by_cases matchKey : k = j
      · subst k; simp
      · have mismatch : (k == j) = false := by simpa using matchKey
        simp [mismatch,Ne.symm matchKey]

theorem condition {xs ys} (ok : flags xs = some ys) (k d) :
    ThorFrontFiles.value ys (.config k d) = some ((lookup k xs).getD d) := by
  rw [ThorFrontFiles.value, exact ok]

def load (r : Request) (disk : List Entry) : Option (Image × Flags) := do
  let c ← config r
  let f ← flags r.flags
  let img := {c with disk}
  guard (ThorFrontDiscovery.valid img)
  return (img,f)

theorem effective {r disk img f} (ok : load r disk = some (img,f)) :
    ThorFrontDiscovery.valid img ∧ img.disk = disk ∧ img.overlay = r.overlays ∧
    img.collections = r.collections ∧
    img.testing = (r.action == .test || r.flags.contains "-build-mode:test") ∧
    (targets r = [] → (img.system,img.arch) = r.host) ∧
    (∀ k d, ThorFrontFiles.value f (.config k d) = some ((lookup k r.flags).getD d)) ∧
    ∀ e ∈ r.overlays, e ∈ ThorFrontDiscovery.files img ∧
      ∀ d ∈ ThorFrontDiscovery.files img, d.key = e.key → d ∈ r.overlays := by
  simp only [load,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨c,conf,_,args,_,good,eq⟩ := ok
  cases eq
  have pol := ThorShipInput.policy conf
  refine ⟨by simpa [guard] using good,rfl,pol.2.2,pol.2.1,pol.1,?_,condition args,?_⟩
  · intro none
    simpa [conf] using ThorShipInput.defaultTarget none
  · intro e inside
    have present : e ∈ ({c with disk} : Image).overlay := pol.2.2.symm ▸ inside
    obtain ⟨member,only⟩ := ThorFrontDiscovery.replacement present
    exact ⟨member,fun d h k => pol.2.2 ▸ only d h k⟩

theorem physical {w r dirs img f}
    (read : ThorShipReads.run w (ThorShipInput.snapshot r dirs) = some img)
    (args : flags r.flags = some f) : load r img.disk = some (img,f) := by
  unfold ThorShipInput.snapshot at read
  cases cfg : config r with
  | none => simp [cfg,ThorShipReads.run] at read
  | some c =>
    rw [cfg] at read
    simp only [ThorShipReads.chain,Option.bind_eq_some_iff] at read
    obtain ⟨rows,_,good⟩ := read
    split at good
    · rename_i valid
      cases good
      simp [load,cfg,args,guard,valid]
    · contradiction

-- A successful snapshot gives a two-way statement. A selected source
-- cannot be invented and an eligible listing member cannot disappear.
open ThorShipReads in
def Listed (w : World) (dirs : List (String × Bool)) (e : Entry) :=
  ∃ path shared names, (path,shared) ∈ dirs ∧
    w (.binding path) = some (.resolved e.dir) ∧ w (.listing e.dir) = some (.members names) ∧
    e.name ∈ names ∧ (if shared then ThorShipInput.support else ThorFrontDiscovery.sourceName) e.name ∧
    w (.file e.dir e.name) = some (.data e.raw)

theorem each {α β : Type} {f : α → Option β} {xs ys}
    (ok : List.mapM f xs = some ys) {x} (hit : x ∈ xs) : ∃ y, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨y,found,zs,more,_⟩ := ok
    rcases List.mem_cons.mp hit with rfl | inside
    · exact ⟨y,found⟩
    · exact ih more inside

open ThorShipReads in
theorem exhaustive {w r dirs img} (read : run w (ThorShipInput.snapshot r dirs) = some img) :
    ∀ e, e ∈ img.disk ↔ Listed w dirs e := by
  intro e
  rw [(ThorShipInput.membership read).2.2.2]
  constructor
  · rintro ⟨path,shared,xs,hit,good,member⟩
    obtain ⟨dir,names,binding,listing,all⟩ := ThorShipInput.listing good
    obtain ⟨rfl,name,eligible,file⟩ := (all e).mp member
    exact ⟨path,shared,names,hit,binding,listing,name,eligible,file⟩
  · rintro ⟨path,shared,names,hit,binding,listing,name,eligible,file⟩
    unfold ThorShipInput.snapshot at read
    split at read
    · contradiction
    rw [chain,ThorShipInput.gather] at read
    obtain ⟨_,loaded,_⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨xs,seen⟩ := each loaded hit
    refine ⟨path,shared,xs,hit,seen,?_⟩
    obtain ⟨dir,ns,b,l,all⟩ := ThorShipInput.listing seen
    cases Option.some.inj (binding.symm.trans b)
    cases Option.some.inj (listing.symm.trans l)
    exact (all e).mpr ⟨rfl,name,eligible,file⟩

def Target (r : Request) (img : Image) :=
  (targets r = [] ∧ (img.system,img.arch) = r.host) ∨
    ∃ flag, targets r = [flag] ∧ (flag.drop 8).toString.splitOn "_" = [img.system,img.arch] ∧
      img.system ≠ "" ∧ img.arch ≠ ""

theorem target {r disk img f} (ok : load r disk = some (img,f)) : Target r img := by
  simp only [load,config,bind,Option.bind_eq_some_iff] at ok
  unfold Target
  split at ok
  · simp_all; obtain ⟨_,_,_,rfl,_⟩ := ok; simp
  · split at ok
    · split at ok
      · simp_all
      · simp_all; obtain ⟨_,_,_,rfl,_⟩ := ok; simp_all
    · simp_all
  · simp_all

end ThorC1Input
