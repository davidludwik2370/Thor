import P3GeneralSourceDirect

/- Relate source-level selection to the table used for execution. At
   this boundary forms and body equations are still needed. The callee
   and its signature must come from the selected original request. -/
namespace Production.Standard.General.Source.Raw
open PartC Control Sequence.Fold
set_option autoImplicit false

variable {α : Type} {s : Universe} {cmd : Argv.Command}
  {a : Catalog.Answers} {k : Callee}

-- One occurrence of the declaration at that key. Include the original
-- parameter names, permissions, result binders and calling convention.
def represents (s : Universe) (a : Catalog.Answers)
    (ds : Equations.Bodies α (s.files.map Prod.fst) cmd) (key : Callee) :=
  ∃ d, Equations.matching ds key = [d] ∧ Types.signature s a key.1 = some d.head

theorem sameHead {ds : Equations.Bodies α (s.files.map Prod.fst) cmd} {h}
    (rep : represents s a ds k) (sig : Types.signature s a k.1 = some h) :
    ∃ d, Equations.matching ds k = [d] ∧ d.head = h := by
  obtain ⟨d,member,exactHead⟩ := rep
  exact ⟨d,member,Option.some.inj (exactHead.symm.trans sig)⟩

-- Even a table with the right key must agree with the source signature.
theorem differentHead {ds : Equations.Bodies α (s.files.map Prod.fst) cmd} {d h}
    (sig : Types.signature s a k.1 = some h) (one : Equations.matching ds k = [d])
    (bad : d.head ≠ h) : ¬represents s a ds k := by
  intro rep
  obtain ⟨other,also,eq⟩ := sameHead rep sig
  rw [one] at also
  cases also
  exact bad eq

theorem dispatch {s a u bs t ns call}
    {ds : Equations.Bodies α (s.files.map Prod.fst) cmd}
    (ok : Direct.select s a u bs t ns = some call)
    (rep : represents s a ds call.head.key) :
    ∃ d, Equations.matching ds call.head.key = [d] ∧ d.head = call.head ∧
      ∀ vs n xs, call.head.enter vs n = some xs →
        (Linking.table (Equations.linked ds) call.head.key).map (fun b => b call.atCall vs n) =
          Equations.meaning cmd (d.rules call.atCall xs n) d.form := by
  obtain ⟨_,_,_,_,_,_,_,_,sig,key⟩ := Direct.origin ok
  obtain ⟨d,one,same⟩ := sameHead rep (h := call.head) (by rw [key]; exact sig)
  exact ⟨d,one,same,fun _ _ _ hit => Equations.selected one _ (by rw [same]; exact hit)⟩

theorem begins {i : Origins.Prepared} {answers}
    {ds : Equations.Bodies α (s.files.map Prod.fst) (Requests.project i.command)}
    (solved : Question.solve s = some answers)
    (start : chooseMain i s = some k)
    (rep : represents s (Question.answers answers) ds k) :
    Equations.mainCall ds k = some (Equations.enterMain k) ∧
    ∃ d, Equations.matching ds k = [d] ∧ d.head = ⟨k,false,"odin",[],[]⟩ ∧
      ∀ serial, (Linking.table (Equations.linked ds) k).map (fun b => b k.1 [] serial) =
        Equations.meaning (Requests.project i.command) (d.rules k.1 [] serial) d.form ∧
        (Equations.meaning (Requests.project i.command) (d.rules k.1 [] serial) d.form).isSome := by
  unfold chooseMain at start
  rw [solved] at start
  change entry i s (Question.answers answers) = some k at start
  simp only [entry,Bind.bind,Option.bind_eq_some_iff] at start
  obtain ⟨_,_,_,_,hit⟩ := start
  obtain ⟨d,one,same⟩ := sameHead rep (mainOrigin hit).2
  have ok : Equations.mainCall ds k = some (Equations.enterMain k) := by
    rw [Equations.mainCall,one]
    simp [Equations.entryHead,same,ordinaryHead,guard]
  obtain ⟨_,other,also,_,result⟩ := Equations.starts ok
  rw [one] at also
  cases also
  exact ⟨ok,d,one,same,result⟩

end Production.Standard.General.Source.Raw
