import P3GraphScan
import P3BlockSteps

/- The scan can neither assume a list of reachable owners as input
   nor diverge on cycles. The measure counts unseen heap objects, then
   occurrences pending examination. It is not a runtime search bound. -/
namespace Production.Standard.Graph
open PartC Blocks
set_option autoImplicit false

structure Frame where
  state : State
  outer : List ScopeFrame
  todo : List Stmt
  pending : List Blocks.Cleanup
  site : Site
  size : Nat

def Frame.rest (f : Frame) : State :=
  {f.state with frames := ⟨f.todo,f.pending⟩::f.outer, binding := none, returning := false}
def Frame.resume (f : Frame) : Resume State :=
  graphResume f.rest f.outer f.todo f.pending f.site f.size

theorem issued (f : Frame) (work) :
    step (f.resume.again work) = issue f.site f.size f.resume work := rfl

def enterWork (root : Ref) (goal : Goal) (cs : Cells) : Work :=
  match goal with
  | .copy dst => .reserve root dst cs cs []
  | .dispose => .free cs

variable (script : Script) (h : Heap) (f : Frame) (root : Ref) (goal : Goal)
abbrev runAt (w : Work) : Flow.Config (machine script) := (h,f.resume.again w)
abbrev scanAt (t : Scan) := runAt script h f (.scan root goal t)

def Outcome (t : Scan) :=
  let m := machine script
  (∃ q, Steps (Flow.motion m) (scanAt script h f root goal t) [] q ∧ Flow.Fault m q) ∨
  ∃ cells, Border h f.size root ⟨[],cells⟩ ∧ Steps (Flow.motion m)
    (scanAt script h f root goal t) [] (runAt script h f (enterWork root goal cells))

theorem earlier {t t'} (go : Flow.motion (machine script) (scanAt script h f root goal t)
    (.advance none (scanAt script h f root goal t'))) (rest : Outcome script h f root goal t') :
    Outcome script h f root goal t := by
  rcases rest with ⟨_,past,bad⟩ | ⟨_,ok,past⟩
  · exact .inl ⟨_,.cons go past,bad⟩
  · exact .inr ⟨_,ok,.cons go past⟩

theorem visible {α : Type} {xs : List (Ref × α)} {r : Ref} {v : α} (eq : xs.lookup r = some v) :
    (r,v) ∈ xs := by
  obtain ⟨l,tail,rfl,_⟩ := List.lookup_eq_some_iff.mp eq
  simp

def pool (h : Heap) := (h.shared.objects.map Prod.fst)
def Available (h : Heap) (cs : Cells) (left : List Ref) :=
  ∀ r ∈ pool h, r ∈ keys cs ∨ r ∈ left

theorem inPool {r y} (yes : readable h (view f.size r) 0 f.size = some y) :
    origin r ∈ pool h := by
  unfold readable at yes
  cases hit : h.shared.objects.lookup (origin (view f.size r).base) with
  | none => simp [hit] at yes
  | some v => exact List.mem_map_of_mem (f := Prod.fst) (visible hit)

theorem normal {q} (base : origin root = root) (route : Path h f.size root q) :
    origin q = q := by
  cases route with
  | here => exact base
  | next _ _ child =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp child
    rfl

theorem walk (base : origin root = root) (left : List Ref) (todo : List Ref) (cs : Cells)
    (budget : Available h cs left) (ok : Border h f.size root ⟨todo,cs⟩) :
    Outcome script h f root goal ⟨todo,cs⟩ := by
  let m := machine script
  cases todo with
  | nil =>
    refine .inr ⟨cs,ok,.cons (out := none) ?_ (.nil _)⟩
    let e : Flow.Move m := ⟨none,none,none,runAt script h f (enterWork root goal cs)⟩
    refine ⟨e,⟨0,?_⟩,?_,rfl,rfl⟩
    · change Flow.perform m h (step (f.resume.again (.scan root goal ⟨[],cs⟩))) = _
      rw [issued]; cases goal <;> rfl
    · intro a eq; contradiction
  | cons x xs =>
    cases cached : cs.lookup x with
    | some v =>
      have hit : (cs.lookup x).isSome := by simp [cached]
      apply earlier script h f root goal _ (walk base left xs cs budget (ok.skip hit))
      let e : Flow.Move m := ⟨none,none,none,scanAt script h f root goal ⟨xs,cs⟩⟩
      refine ⟨e,⟨0,?_⟩,?_,rfl,rfl⟩
      · change Flow.perform m h (step (f.resume.again (.scan root goal ⟨x::xs,cs⟩))) = _
        rw [issued,issue.eq_def];simp only [hit,↓reduceIte]
        rfl
      · intro a eq; contradiction
    | none =>
      let v := match readable h (view f.size x) 0 f.size with
        | some (data,start) => bytesAt m.pointerBytes data start f.size "record"
        | none => (⟨"record",[],[]⟩ : Value)
      let tail := (Scan.mk xs cs).remember x v
      let e : Flow.Move m := ⟨f.site,some (.read (view f.size x) 0 f.size),none,
        scanAt script h f root goal tail⟩
      have tried : Flow.Tried m (scanAt script h f root goal ⟨x::xs,cs⟩) e := by
        refine ⟨0,?_⟩
        change Flow.perform m h (step (f.resume.again (.scan root goal ⟨x::xs,cs⟩))) = _
        rw [issued,issue.eq_def]; simp only [cached, Option.isSome_none, Bool.false_eq_true,↓reduceIte]
        rfl
      by_cases legal : Flow.Allowed (scanAt script h f root goal ⟨x::xs,cs⟩) e
      · obtain ⟨⟨data,start⟩,good⟩ := legal (.read (view f.size x) 0 f.size) rfl trivial
        change readable h (view f.size x) 0 f.size = some (data,start) at good
        have got : image h f.size x = some v := by simp [image,v,good]; rfl
        have here := normal h f root base (ok.reached x (.inl List.mem_cons_self))
        have hx : x ∈ left := by
          have cell := inPool h f good
          rw [here] at cell
          exact (budget x cell).resolve_left (by rw [← found,cached]; simp)
        have next : Available h tail.saved (left.erase x) := by
          intro r was
          by_cases same : r = x
          · subst r; exact .inl List.mem_cons_self
          · exact (budget _ was).imp (fun prior => List.mem_cons_of_mem _ prior)
              (List.mem_erase_of_ne same).mpr
        exact earlier script h f root goal ⟨e,tried,legal,rfl,rfl⟩
          (walk base (left.erase x) tail.pending tail.saved next (ok.load cached got))
      · exact .inl ⟨_,.nil _,e,tried,legal⟩
termination_by (left.length,todo.length)
decreasing_by
  · have nz := List.length_pos_of_mem hx
    apply Prod.Lex.left
    rw [List.length_erase_of_mem hx]; omega
  · subst todo; apply Prod.Lex.right; exact Nat.lt_succ_self _

theorem finite (base : origin root = root) :
    Outcome script h f root goal ⟨[root],[]⟩ :=
  walk script h f root goal base (pool h) [root] [] (fun _ mem => .inr mem) (first _ _ _)

end Production.Standard.Graph
