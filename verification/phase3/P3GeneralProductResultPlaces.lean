import P3GeneralProductCellLaws
import P3GeneralProductRoutes

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

open Agreement.Activation

def resultPlace (d : Ports) (n : Nat) (r : Root) : Address :=
  ⟨slot (r.binder,d.callee.2) false n,[],r.type⟩

-- The original lexical key selects the activation's physical slot.
-- Every field is present immediately, including those with nil headers.
theorem allocated {d n slots cells r}
    (init : outputsAt d n = some (slots,cells))
    (given : r ∈ d.results) (named : r.name.isEmpty = false) :
    (slot (r.binder,[]) false n,Operand.place (resultPlace d n r)) ∈ slots ∧
    (cells.map Prod.fst).Nodup ∧
    ∃ group, (resultPlace d n r).initial d.catalogue = some group ∧
      ∀ item ∈ group, item ∈ cells := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp init
  obtain ⟨rows,bound,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,distinct,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  have mem : r ∈ d.results.filter (!·.name.isEmpty) :=
    List.mem_filter.mpr ⟨given,by simp [named]⟩
  obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp mem
  have eq := (Origins.position bound).2 i
  have lt := (List.getElem?_eq_some_iff.mp here).choose
  rw [(Origins.position bound).1] at lt
  rw [here,Option.bind_some,List.getElem?_eq_getElem lt] at eq
  obtain ⟨group,start,entry⟩ := Option.bind_eq_some_iff.mp eq
  have row := List.getElem_mem (l := rows) lt
  rw [← Option.some.inj entry] at row
  exact ⟨List.mem_map_of_mem (f := Prod.fst) row,by simpa [guard,failure] using distinct,
    group,start,fun item present => List.mem_flatMap.mpr ⟨_,row,present⟩⟩

theorem initialField {a : Address} {c slots group} {i : Nat} {k field}
    (init : a.initial c = some group) (keys : a.keys c = some slots)
    (part : slots[i]? = some (k,field)) :
    ∃ value, zero field.type = some value ∧ group[i]? = some (k,value) := by
  obtain ⟨_,seen,each⟩ := Option.bind_eq_some_iff.mp init
  rw [keys] at seen
  cases seen
  have eq := (Origins.position each).2 i
  have lt := (List.getElem?_eq_some_iff.mp part).choose
  rw [(Origins.position each).1] at lt
  rw [part,Option.bind_some,List.getElem?_eq_getElem lt] at eq
  obtain ⟨v,ok,eq⟩ := Option.bind_eq_some_iff.mp eq
  exact ⟨v,ok,(List.getElem?_eq_getElem lt).trans eq.symm⟩

theorem freshResults {d : Ports} {m n : Nat} (different : m ≠ n) (x y : Root) :
    (resultPlace d m x).root ≠ (resultPlace d n y).root := by
  intro same
  have sameLife := congrArg Slot.life same
  exact different (by simpa [resultPlace,slot] using sameLife)


-- A successfully recovered activation must actually have opened its
-- output cells. A failed frame constructor has no step to a return.
theorem opened {p rows z} (ran : Recovered p rows z) :
    ∃ slots cells, outputsAt z.unit.ports z.site.id.serial = some (slots,cells) := by
  obtain ⟨chosen,q,t,k,xs,ys,vs,locals,outs,run,_,atEntry,_⟩ := ran
  obtain ⟨f,args,fs,first,rest,lookup,_,start,_,steps⟩ := Stack.entered run
  change (choose p z.site.declaration).map (body p) = some f at lookup
  rw [chosen,Option.map_some] at lookup
  cases lookup
  have actual : Stack.args (α := Datum) q.2.current = args := by rw [start]; rfl
  rw [actual] at atEntry
  cases seen : outputsAt z.unit.ports z.site.id.serial with
  | some pair => exact ⟨_,_,rfl⟩
  | none =>
    simp only [body,atEntry,seen] at steps
    cases steps with
    | stop hit => contradiction
    | step _ tried _ _ =>
      obtain ⟨_,hit⟩ := tried
      contradiction

theorem resultFromSource {host req n log z r}
    (done : inspectSource host req n = some log) (visited : z ∈ log.frames)
    (declared : r ∈ z.unit.ports.results) (named : r.name.isEmpty = false) :
    FromFile host req z ∧ z.claim ∧
    ∃ env cells,
      outputsAt z.unit.ports z.site.id.serial = some (env,cells) ∧
      (slot (r.binder,[]) false z.site.id.serial,
        Operand.place (resultPlace z.unit.ports z.site.id.serial r)) ∈ env ∧
      (cells.map Prod.fst).Nodup ∧
      ∃ group, (resultPlace z.unit.ports z.site.id.serial r).initial z.unit.ports.catalogue =
        some group ∧ ∀ item ∈ group, item ∈ cells := by
  obtain ⟨p,_,ok⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨_,ran⟩,claim⟩ := claimed ok visited
  obtain ⟨env,cells,start⟩ := opened ran
  exact ⟨(sourceContract done visited).1,claim,env,cells,start,allocated start declared named⟩

end Production.Standard.General.History.SourcePlace.Calls.Products
