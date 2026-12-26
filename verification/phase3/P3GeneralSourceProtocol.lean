import P3GeneralSourceRequests

/- Turn discovery and package binding into ordinary read requests.
   A continuation may use the result for further checks. It cannot
   turn failure to elaborate into evidence that a program is invalid. -/
namespace Production.Standard.General.Source.Raw
open PartC (Platform Effect)
open ThorShipReads (World)
open Control Resolved.Core
set_option autoImplicit false

namespace Replies

def mask (paths : List String) (w : World) : World
  | .binding p => if p ∈ paths then w (.binding p) else none
  | _ => none

def ask : List String → (World → Flow.Plan) → Flow.Plan
  | [], k => k (fun _ => none)
  | p :: ps, k => .ask (.binding p) fun reply =>
    ask ps fun w => k fun
      | .binding t => if t = p then reply else w (.binding t)
      | q => w q

theorem gather (w : World) (es : List Effect) (paths : List String) (k : World → Flow.Plan) :
    Flow.resolve w es (ask paths k) = Flow.resolve w es (k (mask paths w)) := by
  induction paths generalizing k with
  | nil =>
    have h : mask [] w = fun _ => none := by funext q; cases q <;> simp [mask]
    rw [ask,h]
  | cons p ps ih =>
    rw [ask, Flow.resolve, ih]
    apply congrArg (Flow.resolve w es)
    apply congrArg k
    funext q
    cases q <;> simp [mask]
    split <;> simp_all

abbrev Answer := Option (Project Item)

abbrev index := assemble

def program (i : Origins.Prepared) (s : Universe) : Answer := do
  let (key,rs) ← Body.selectedGraph s i
  return Body.executableBody rs key

def elaborate (p : Platform) (i : Origins.Prepared) (fs : Files) (v : World) : Answer :=
  (index p i fs v).bind (program i)

def paths (fs : Files) (b : SDK.Bundle) :=
  ((fs ++ b.extra).flatMap (queries b.context)).filter (fun d => !b.dirs.contains d)

def bindFiles (p : Platform) (i : Origins.Prepared) (k : Option Universe → Flow.Plan) :
    Option Files → Flow.Plan
  | none => k none
  | some fs =>
    match SDK.bundle p (Requests.key i) fs with
    | none => k none
    | some b => ask (paths fs b) (fun v => k (assembled fs b v))

theorem files (p : Platform) (i : Origins.Prepared) (k : Option Universe → Flow.Plan)
    (w : World) (es : List Effect) (fs : Option Files) :
    Flow.resolve w es (bindFiles p i k fs) =
      Flow.resolve w es (k (fs.bind (fun xs => index p i xs w))) := by
  cases fs with
  | none => rfl
  | some xs =>
    rw [bindFiles,Option.bind_some]
    unfold index assemble
    cases SDK.bundle p (Requests.key i) xs with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      rw [gather]
      simp only [assembled]
      rw [project (w := SDK.bindings b (mask (paths xs b) w)) (v := SDK.bindings b w)
        (c := b.context) (fs := xs ++ b.extra) (fun t mem => by
          by_cases h : t ∈ b.dirs
          · rw [SDK.installed _ _ h,SDK.installed _ _ h]
          · have ht : t ∈ paths xs b := List.mem_filter.mpr ⟨mem,by simp [h]⟩
            rw [SDK.preserved _ _ h,SDK.preserved _ _ h,mask,ite_eq_left ht])]

-- The same discovery answers feed all passes, including passes
-- that need the rest of the project even when there is no valid main.
def fetch (p : Platform) (i : Origins.Prepared) (k : Option Universe → Flow.Plan) : Flow.Plan :=
  match config p i with
  | none => k none
  | some img => .graph i.root (follow p i img) fun q => bindFiles p i k (q.bind (finish img))

theorem collected (p : Platform) (i : Origins.Prepared) (w : World) (es : List Effect)
    (k : Option Universe → Flow.Plan) :
    Flow.resolve w es (fetch p i k) = Flow.resolve w es (k (collect w p i)) := by
  unfold fetch collect Raw.read
  cases config p i with
  | none => rfl
  | some img => rw [Flow.resolve,files]; rfl

def start (p : Platform) (i : Origins.Prepared) (k : Answer → Flow.Plan) : Flow.Plan :=
  if (config p i).any (fun img => ["amd64","arm64","aarch64"].contains img.arch) then
    fetch p i fun s => k (s.bind (program i))
  else k none

theorem read (p : Platform) (i : Origins.Prepared) (w : World) (es : List Effect) (k : Answer → Flow.Plan) :
    Flow.resolve w es (start p i k) = Flow.resolve w es (k (Body.prepared w p i)) := by
  unfold start Body.prepared
  cases config p i with
  | none => rfl
  | some img =>
    simp only [Option.any_some,Bind.bind,Option.bind_some,guard]
    split
    · rw [collected]; rfl
    · rfl

def requests (p : Platform) (i : Origins.Prepared) (k : Answer → Flow.Plan) : Flow.Plan :=
  if Requests.executable i.command then start p (Requests.key i) k else k none

theorem source (p : Platform) (i : Origins.Prepared) (w : World) (es : List Effect) (k : Answer → Flow.Plan) :
    Flow.resolve w es (requests p i k) = Flow.resolve w es (k (Body.fromSource w p i)) := by
  unfold requests Body.fromSource
  split
  · exact read _ _ _ _ _
  · rfl

end Replies
end Production.Standard.General.Source.Raw
