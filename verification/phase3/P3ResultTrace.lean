import P3ResultProofs
import P3DecisionTrace

/- Return from an arbitrary producer into a suspended expression. The
   trace begins when its frame has completed normal cleanup. The proof
   leaves the chosen continuation intact, including possible effects. -/
namespace Production.Standard.Calls.Results
open PartC Flow
open Production.Standard.Calls.Decision
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable (fs : Package) (done caller : Frame) (saved : List Frame)
  (p : Site) (remaining : List Step) (pending : List (Site × Site)) (outer : List Scope)

def suspended (values : List Datum) (ok : Bool) (failure : List Step) : State :=
  ⟨{done with scopes := [], returning := true, stack := values ++ [.flag ok]},
    {caller with returning := false, scopes :=
      ⟨.unpack (values.length+1)::.branch p [] failure::remaining,pending⟩::outer}::saved⟩

def continued (values : List Datum) : State :=
  ⟨{caller with returning := false, scopes := ⟨remaining,pending⟩::outer,
                stack := values.reverse ++ caller.stack},saved⟩

def onMiss (defaults : List Step) : State :=
  atCode caller saved (⟨remaining,pending⟩::outer) defaults caller.stack

theorem resumed (values : List Datum) (ok : Bool) (failure : List Step) :
    Quiet fs (suspended done caller saved p remaining pending outer values ok failure)
      ⟨{caller with returning := false, scopes := ⟨.branch p [] failure::remaining,pending⟩::outer,
                    stack := .flag ok::(values.reverse ++ caller.stack)},saved⟩ := by
  apply Quiet.hop rfl
  have order := flip (values ++ [.flag ok]) caller.stack
  simp only [List.length_append,List.length_singleton,List.reverse_append,
    List.reverse_singleton,List.cons_append,List.nil_append] at order
  refine .hop (p := none) ?_ (.same _)
  simp only [next?,advance,suspended,order]
  rfl

def route (values : List Datum) (ok : Bool) (defaults : List Step) : State :=
  suspended done caller saved p remaining pending outer values ok
    (List.replicate values.length .discard ++ defaults)

def selected (values : List Datum) (ok : Bool) (defaults : List Step) : State :=
  if ok then continued caller saved remaining pending outer values
  else onMiss caller saved remaining pending outer defaults

theorem fork (values : List Datum) (ok : Bool) (defaults : List Step) :
    Quiet fs (route done caller saved p remaining pending outer values ok defaults)
      (selected caller saved remaining pending outer values ok defaults) := by
  refine Quiet.transit (resumed fs done caller saved p remaining pending outer values ok _) ?_
  cases ok with
  | true => exact success fs caller saved p remaining pending outer _ _
  | false =>
    have release := miss fs caller saved p remaining pending outer defaults values.reverse caller.stack
    rw [List.length_reverse] at release
    exact release

-- The same control evidence constrains execution and vet reachability
-- on any heap. Neither transition can touch a saved destination or owner.
theorem observations (values : List Datum) (ok : Bool) (defaults : List Step) (h : Heap) :
    let x := route done caller saved p remaining pending outer values ok defaults
    let y := selected caller saved remaining pending outer values ok defaults
    Steps (motion (machine fs)) (h,x) [] (h,y) ∧
      ∀ before, Vetting.Reach (memory (machine fs)) (h,x) before →
        ∃ extra, Vetting.Reach (memory (machine fs)) (h,y) (before ++ extra) := by
  have path := fork fs done caller saved p remaining pending outer values ok defaults
  exact ⟨path.runtime h,path.reachable h⟩

end Production.Standard.Calls.Results
