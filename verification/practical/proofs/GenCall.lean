import GenBinding
import SeqSource

namespace Practical.Generic
open PartC Production Production.Standard.General Production.Standard.General.Control
set_option autoImplicit false
variable {α β : Type} {p : Control.Project α} {ds : Linking.Modules α β}

-- Forwarding of an arbitrary pack (including the saved target value)
-- through any number of fresh specializations.
inductive Forward : List α → List α → Prop where
  | same (vs) : Forward vs vs
  | pass {xs ys n locals} {h : Linking.Head β} (ok : h.enter xs n = some locals)
      (rest : Forward (locals.map Linking.Input.value) ys) : Forward xs ys

theorem unchanged {xs ys : List α} (path : Forward (β := β) xs ys) : xs = ys := by
  induction path with
  | same => rfl
  | pass ok _ ih => exact (Linking.passed ok).2.1.symm.trans ih

theorem dispatch {flag resolve target h n xs ptr saved k j cs ys groups t l site key zs pos vs u m d locals}
    (capture : Runs p target h n xs (.normal ptr) k j) (pass : Forward (β := β) ptr saved)
    (hit : resolve saved = some key) (args : Arguments p cs k j ys groups t l)
    (graph : p.table = Linking.table ds) (found : Linking.resolve ds key = some d)
    (entered : d.header.enter groups.flatten l = some locals)
    (body : Runs p (d.eval site locals l) t (l+1) zs (.ret pos vs) u m) :
    d.header.key = key ∧ locals.map Linking.Input.value = groups.flatten ∧
    (∀ row ∈ locals, row.storage = slot (row.formal.binder,key.2) false l) ∧
    Runs p (indirect flag resolve target site cs) h n (xs ++ (ys ++ zs)) (.normal vs) u m := by
  have eq := (Linking.member found).2
  refine ⟨eq,(Linking.passed entered).2.1,?_,Seq.Link.callback (key := key) capture ?_ args ?_⟩
  · simpa [eq] using (Linking.passed entered).2.2
  · rwa [unchanged pass]
  · have run : Runs p (.call key site groups.flatten) t l zs (.normal vs) u m :=
      Control.invoke (body := d.activate) (pos := pos)
        (by simp [graph,Linking.table,found]) (by simpa [Linking.Definition.activate,entered] using body)
    intro fs
    refine .cons (out := none) ?_ (run fs)
    refine ⟨⟨site,some (.indirect (some key.1)),none,t,State.mk (.call key site groups.flatten) fs l⟩,
      ⟨0,rfl⟩,?_,rfl,rfl⟩
    intro a eq' _
    cases eq'
    simp [Vetting.legal]

end Practical.Generic
