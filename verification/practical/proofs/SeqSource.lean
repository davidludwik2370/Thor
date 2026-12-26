import SeqPlaces
import P3GeneralIndirect

namespace Practical.Seq.Link
open PartC Production Production.Standard.General Production.Standard.General.Control
set_option autoImplicit false
variable {α : Type} {p : Control.Project α}

abbrev Atom (α : Type) := Op (Heap × Nat) Effect (Exit α) (List α)

-- Evidence is needed only for the operands reached, on their incoming
-- heaps. An escaping operand has no premise at all about later ones.
inductive Path (p : Control.Project α) :
    List (Term α) → List (Atom α) → Heap → Nat → Prop where
  | empty (h n) : Path p [] [] h n
  | next {a tail op ops h n k j es vs}
      (step : op (h,n) = ((k,j),es,Sum.inr vs))
      (run : Runs p a h n es (.normal vs) k j)
      (rest : Path p tail ops k j) : Path p (a::tail) (op::ops) h n
  | stop {a tail op ops h n k j es r}
      (step : op (h,n) = ((k,j),es,Sum.inl r))
      (run : Runs p a h n es r k j) (out : ∀ vs, r ≠ .normal vs) :
      Path p (a::tail) (op::ops) h n

def unpack (r : Sum (Exit α) (List (List α))) : Exit α :=
  r.elim id fun vs => .normal vs.flatten

theorem ordered_path {terms ops h n} (ok : Path p terms ops h n) (i : Nat) :
    let r := loop ops i (h,n) [] []
    Runs p (ordered terms) h n (r.calls.flatMap Prod.snd) (unpack r.result) r.state.1 r.state.2 := by
  rw [captured]
  suffices go : ∀ (f : List (List α) → List α),
      let r := source ops i (h,n)
      Runs p (collect terms fun xs => values (f xs)) h n (r.calls.flatMap Prod.snd)
        (r.result.elim id (fun xs => .normal (f xs))) r.state.1 r.state.2 from go List.flatten
  induction ok generalizing i with
  | empty h n => exact fun f => finish _ h n
  | @next a tail op ops aH aN k j es vs step run _ ih =>
    intro f
    simp only [source, step, List.flatMap_cons, collect]
    have rest := ih (i+1) (fun xs => f (vs :: xs))
    apply Control.bind run
    cases hm : (source ops (i+1) (k,j)).result <;>
      simpa [hm] using rest
  | stop step run out =>
    intro f
    simp only [source, step, List.flatMap_cons, List.flatMap_nil, List.append_nil, collect]
    exact escape run out _

theorem places {lhs rhs h n k j t l xs ys dst vals effects r u m}
    {write : α → α → Term α}
    (addresses : Arguments p lhs h n xs dst k j)
    (operands : Arguments p rhs k j ys vals t l)
    (arity : dst.flatten.length = vals.flatten.length)
    (stores : Runs p ((dst.flatten.zip vals.flatten).foldr
      (fun pair tail => sequence (write pair.1 pair.2) tail) skip) t l effects r u m) :
    Runs p (Control.assign write lhs rhs) h n (xs ++ (ys ++ effects)) r u m :=
  assigned addresses operands (by simpa [Control.commit, arity] using stores)

theorem callback {flag resolve target h n xs ptr k j cs ys groups t l site key zs r u m}
    (capture : Runs p target h n xs (.normal ptr) k j) (hit : resolve ptr = some key)
    (args : Arguments p cs k j ys groups t l)
    (invokeSaved : Runs p (.action (.indirect site key.1 (.call key site groups.flatten))) t l zs r u m) :
    Runs p (indirect flag resolve target site cs) h n (xs ++ (ys ++ zs)) r u m := by
  apply Control.bind capture
  simp only [hit]
  exact Control.bind args.done invokeSaved

theorem skipped {test yes no h n xs vs k j ys r t l} {truth : List α → Bool}
    (guarded : Runs p test h n xs (.normal vs) k j) (off : truth vs = false)
    (arm : Runs p no k j ys r t l) :
    Runs p (branch truth test yes no) h n (xs ++ ys) r t l :=
  selected guarded (by simpa [off] using arm)

theorem live {p : Control.Project α} (h : Heap) (n : Nat) (v : α) :
    Path p [values [v]] [(fun s => (s, [], .inr [v]))] h n :=
  .next rfl (finish _ h n) (.empty _ _)

end Practical.Seq.Link
