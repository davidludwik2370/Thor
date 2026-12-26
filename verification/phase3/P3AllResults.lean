import P3RowSound
import P3CallProofs

/- Universal upper bounds on finite observations. No existence premise is
   hidden here. For the concrete case, successful evaluation of each
   history supplies existence independently. This rule works even when
   distinct paths reconverge with different heap generations. -/
namespace Production.Standard.Flow
open PartC
set_option autoImplicit false

variable {S : Type} {sys : Dynamics S} {q r : S} {a : Answer} {n : Nat}

def Within (sys : Dynamics S) : Nat → S → Answer → Prop
  | 0,_,_ => False
  | n+1,q,a =>
    (∀ reason heap, sys q (.halt reason heap) → a = ⟨[],reason,heap⟩) ∧
    (∀ out r, sys q (.advance out r) →
      ∃ b, a = {b with output := out.toList ++ b.output} ∧ Within sys n r b)

theorem suffix {es} (path : Steps sys q es r) (w : Within sys n q a) :
    ∃ k b, a = {b with output := es ++ b.output} ∧ Within sys k r b := by
  induction path generalizing n a with
  | nil => exact ⟨n,a,rfl,w⟩
  | cons first _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨b,rfl,tail⟩ := w.2 _ _ first
      obtain ⟨k,c,rfl,last⟩ := ih tail
      exact ⟨k,c,by simp only [List.append_assoc],last⟩

theorem cannotLoop (w : Within sys n q a) (silent : Silent sys q) : False := by
  induction n generalizing q a with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨f,rfl,h⟩ := silent
    obtain ⟨b,_,tail⟩ := w.2 _ _ (h 0)
    exact ih tail ⟨fun i => f (i+1),rfl,fun i => h (i+1)⟩

theorem uniqueFinish {o} (w : Within sys n q a) (hit : Observed sys q o) :
    o = .finite a.output a.result a.shared := by
  cases o with
  | finite _ _ _ =>
    obtain ⟨_,path,done⟩ := hit
    obtain ⟨k,b,rfl,last⟩ := suffix path w
    cases k with
    | zero => contradiction
    | succ k => rw [last.1 _ _ done]; simp
  | silent _ =>
    obtain ⟨_,path,loop⟩ := hit
    obtain ⟨_,_,_,last⟩ := suffix path w
    exact (cannotLoop last loop).elim
  | infinite _ =>
    obtain ⟨_,prefixes⟩ := coherentPrefixes hit
    obtain ⟨_,_,eq,_⟩ := suffix (prefixes (a.output.length+1)) w
    have len := congrArg (fun v : Answer => v.output.length) eq
    simp only [List.length_append,List.length_map,List.length_range] at len
    omega

end Production.Standard.Flow

namespace Production.Standard.Contracts.Rows.Caller
open PartC
set_option autoImplicit false

variable {scripts : List (List Op)} {e : Entry}

theorem running {q : Flow.Config (machine scripts e)} {n a}
    (ctrl : ∃ c, q.2 = State.running c)
    (hit : Flow.finish (m := machine scripts e) n q = some a) :
    Flow.Within (Flow.motion (machine scripts e)) n q a := by
  induction n generalizing q a with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨s,control⟩ := ctrl
    have firstStep (i : Nat) :
        Flow.perform (machine scripts e) q.1 ((machine scripts e).next q.2 i) =
        Flow.first (m := machine scripts e) q := by
      unfold Flow.first
      rw [control]
      rfl
    rw [Flow.finish] at hit
    constructor
    · rintro why heap ⟨rfl,i,stop⟩
      rw [firstStep] at stop
      rw [stop] at hit
      exact (Option.some.inj hit).symm
    · rintro out r ⟨edge,⟨i,tried⟩,_,rfl,rfl⟩
      rw [firstStep] at tried
      rw [tried] at hit
      simp only at hit
      split at hit
      · obtain ⟨b,more,rfl⟩ := Option.map_eq_some_iff.mp hit
        unfold Flow.first at tried
        rw [control] at tried
        exact ⟨b,rfl,ih (stays (instr := step s) tried) more⟩
      · contradiction

theorem uniform {hs : Helpers} {out : List Effect} (n : Nat) (ne : scripts ≠ [])
    (test : ∀ code ∈ scripts, Flow.finish (m := machine scripts (invoke hs)) n
      (beginState scripts (invoke hs) code) = some ⟨out,.returned [],Literal.initial⟩)
    (args : List String) (stdin : ThorInput.Bytes) :
    Flow.Returns (Flow.runtime (runtime hs scripts) []) args stdin out []
      {Literal.initial with external := stdin} := by
  have safe := allFrom (e := invoke hs) (fun _ => True) trivial ne (fun code mem => ⟨_,_,test code mem⟩)
  cases scripts with
  | nil => contradiction
  | cons x xs =>
    let m := machine (x::xs) (invoke hs)
    let root : Flow.Config m := (⟨{Literal.initial with external := stdin},1⟩,
      State.start ((x::xs).map beginCode))
    have start : Flow.enter m (Flow.initial args stdin) = some root := rfl
    refine ⟨rfl,?_⟩
    rintro o ⟨q,entry,allowed⟩
    cases Option.some.inj (start.symm.trans entry)
    have seen := (Flow.soundStartup m safe ⟨args,stdin,trivial,start⟩).mp allowed
    apply Flow.uniqueFinish (a := ⟨out,.returned [],{Literal.initial with external := stdin}⟩)
      (n := n+1) _ seen
    constructor
    · rintro why heap ⟨_,i,stop⟩
      change Sum.inr _ = Sum.inl _ at stop
      contradiction
    · rintro effect r ⟨edge,⟨i,tried⟩,_,rfl,rfl⟩
      let c := ((x::xs).map beginCode)[i]?.getD (beginCode x)
      have mem : c ∈ (x::xs).map beginCode := chosen (beginCode x) (xs.map beginCode) i
      obtain ⟨code,inside,same⟩ := List.mem_map.mp mem
      change Sum.inr (⟨none,none,none,root.1,State.running c⟩ : Flow.Move m) = Sum.inr edge at tried
      cases tried
      rw [← same]
      have finite := Flow.changeInput (m := m) stdin n (beginState (x::xs) (invoke hs) code)
      rw [test code inside] at finite
      exact ⟨_,rfl,running (scripts := x::xs) (e := invoke hs) ⟨_,rfl⟩ finite⟩

end Production.Standard.Contracts.Rows.Caller
