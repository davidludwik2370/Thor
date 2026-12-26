import ThorParsedPayload

/- Selection is a computation. An unsupported form cannot be mistaken
   for a successful empty program or a definitive source rejection.
   The target loader in this module can only see the delivered image. -/
namespace ThorParsedDelivery
open ThorFrontDiscovery (Image)
open ThorParsedLink (Session session)
open ThorParsedPublication (Manifest emit physical)
open ThorParsedHost (History cold)
open ThorParsedReadback (align decode)
open ThorParsedRecipe (linked program)
open ThorParsedInvocation (load)
open ThorSemanticProgram (Diagnostic)
set_option synthInstance.maxSize 2400
set_option maxRecDepth 16000
set_option maxHeartbeats 3600000

structure Request where
  root : String
  flags : ThorFrontFiles.Flags
  fuel : Nat
  limit : Nat
  options : ThorParsedJobs.Settings
  name : String

inductive Stop where
  | frontend | assembly | readback
  deriving DecidableEq

inductive Result where
  | reject (d : Diagnostic)
  | unsupported (why : Stop)
  | delivered (m : Manifest)
  deriving DecidableEq

def read (r : Request) (img : Image) :=
  load false img r.root r.flags r.fuel r.limit r.options cold r.name

def arrived (r : Request) (disk : Image) :=
  decode disk r.root r.flags r.fuel r.limit r.options r.name >>= program

def check (r : Request) (s : Session) (img : Image) (m : Manifest) :=
  align s img r.root r.flags r.fuel r.limit r.options r.name m

def phase (r : Request) (img : Image) : Option Session → Result
  | none => .unsupported .frontend
  | some s =>
    match emit s with
    | none => .unsupported .assembly
    | some m => if check r s img m then .delivered m else .unsupported .readback

def dispatch (r : Request) (img : Image) (h : History) : Result :=
  match ThorParsedReview.report img r.root r.flags with
  | some (.reject d) => .reject d
  | _ => phase r img (session true img r.root r.flags r.fuel r.limit r.options h)

theorem independent (r img h) : dispatch r img h = dispatch r img cold := by
  simp only [dispatch,ThorParsedLink.replay]

theorem rejected {r img h d} : dispatch r img h = .reject d ↔
    ThorParsedReview.report img r.root r.flags = some (.reject d) := by
  unfold dispatch
  split
  · simp_all
  · next hn =>
    have no : ¬ ThorParsedReview.report img r.root r.flags = some (.reject d) := hn d
    unfold phase
    repeat' first | split | simp | exact no

theorem active {r img h m} (ok : dispatch r img h = .delivered m) :
    ∃ s, session true img r.root r.flags r.fuel r.limit r.options h = some s ∧
      emit s = some m ∧ check r s img m := by
  unfold dispatch at ok
  split at ok
  · contradiction
  · unfold phase at ok
    split at ok
    · contradiction
    · next s e =>
      split at ok
      · contradiction
      · next p a =>
        split at ok
        · next b => cases ok; exact ⟨s,e,a,b⟩
        · contradiction

theorem ready {s m root name}
    (ok : emit s = some m) (yes : (ThorParsedRecipe.plan s root name).isSome) :
    (linked s root name).isSome := by
  simp only [emit,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨ds,h,_⟩ := ok
  obtain ⟨p,a⟩ := Option.isSome_iff_exists.mp yes
  simp [linked,h,(ThorParsedRecipe.keys a).2]

theorem installed {r img h m} (ok : dispatch r img h = .delivered m) :
    (read r img).isSome ∧ arrived r (physical img m.2) = read r img ∧
    ThorParsedPublication.publish img r.root r.flags r.fuel r.limit r.options h = some m ∧
    (m.2.map (ThorFrontDiscovery.Entry.key ∘ ThorParsedPublication.output)).Nodup := by
  obtain ⟨s,a,b,c⟩ := active ok
  obtain ⟨p,t,d,e,_⟩ := ThorParsedReadback.aligned c
  have status : read r img = linked s r.root r.name := by
    rw [ThorParsedLink.replay] at a
    simp only [read,load,a]
    rfl
  have valid := ready b (Option.isSome_iff_exists.mpr ⟨p,t⟩)
  refine ⟨status.symm ▸ valid,?_,?_,(ThorParsedPublication.required b img).2.1⟩
  · rw [status,e,arrived,d]
    rfl
  · rw [ThorParsedPublication.publish,a]
    exact b

end ThorParsedDelivery
