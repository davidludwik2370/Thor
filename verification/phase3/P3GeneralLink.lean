import P3GeneralOrder

/- Linking after name resolution and specialization. The key is a
   declaration occurrence with its type and value substitutions. File
   or discovery order must not select an overload or a specialization.
   Lexical lookup of the selected name precedes this step. -/
namespace Production.Standard.General.Linking
open PartC Control
set_option autoImplicit false

structure Formal (β : Type) where
  name : String
  binder : Site
  param : Parameter β

structure Head (β : Type) where
  key : Callee
  pureFn : Bool
  convention : String
  inputs : List (Formal β)
  outputs : List (Result β)

variable {α β : Type}
def Head.signature (h : Head β) : Signature β :=
  ⟨h.pureFn,h.convention,h.inputs.map Formal.param,h.outputs.map Result.type⟩

def fromHeader (h : Calls.Header) (vars : List (String × Value)) : Head Calls.Ty :=
  ⟨(h.decl,vars),h.pureFn,"odin",
    h.params.map (fun (k,b) => ⟨k,b.atName,⟨b.ty,b.permission,b.ty.capture,false⟩⟩),results h⟩

theorem headerOrder (h : Calls.Header) (vars) :
    ((fromHeader h vars).signature.arguments.map Parameter.type =
      h.params.map (fun row => row.2.ty)) ∧
    (fromHeader h vars).signature.results = h.results ∧
    (fromHeader h vars).key = (h.decl,vars) := by
  refine ⟨?_,(General.ordered h).1,rfl⟩
  simp [Head.signature,fromHeader,Function.comp_def]

-- The names are for lookup in the *callee*. Actuals have already
-- been evaluated, matched to parameters and expanded at this point.
structure Input (α β : Type) where
  formal : Formal β
  storage : Slot
  value : α

def Head.enter (h : Head β) (args : List α) (activation : Nat) :
    Option (List (Input α β)) :=
  if h.inputs.length = args.length then
    some ((h.inputs.zip args).map fun (f,v) =>
      ⟨f,slot (f.binder,h.key.2) false activation,v⟩)
  else none

theorem passed {h : Head β} {args : List α} {n locals}
    (entry : h.enter args n = some locals) :
    locals.map Input.formal = h.inputs ∧ locals.map Input.value = args ∧
    ∀ row ∈ locals, row.storage = slot (row.formal.binder,h.key.2) false n := by
  unfold Head.enter at entry
  split at entry
  · rename_i size
    cases entry
    constructor
    · simpa [Function.comp_def] using List.map_fst_zip (Nat.le_of_eq size)
    constructor
    · simpa [Function.comp_def] using List.map_snd_zip (Nat.le_of_eq size.symm)
    · intro row found
      obtain ⟨⟨f,v⟩,_,rfl⟩ := List.mem_map.mp found
      rfl
  · contradiction

theorem distinct {h : Head β} {args args' : List α} {n m left right}
    (call : h.enter args n = some left) (again : h.enter args' m = some right)
    (fresh : n ≠ m) {x y} (first : x ∈ left) (second : y ∈ right) :
    x.storage ≠ y.storage := by
  rw [(passed call).2.2 _ first,(passed again).2.2 _ second]
  simp [slot,fresh]

structure Definition (α β : Type) where
  header : Head β
  eval : Site → List (Input α β) → Nat → Term α

def Definition.activate (d : Definition α β) : Body α :=
  fun site vs n =>
    match d.header.enter vs n with
    | some locals => d.eval site locals n
    | none => .action (.stop (.failed "unmatched argument count"))

abbrev Modules (α β : Type) := List (List (Definition α β))

def candidates (ds : Modules α β) (key : Callee) :=
  ds.flatten.filter (fun d => decide (d.header.key = key))

def resolve (ds : Modules α β) (key : Callee) : Option (Definition α β) :=
  match candidates ds key with
  | [d] => some d
  | _ => none

def table (ds : Modules α β) : Table α := fun key =>
  (resolve ds key).map Definition.activate

theorem unique {ds : Modules α β} {key d} :
    resolve ds key = some d ↔ candidates ds key = [d] := by
  unfold resolve
  cases candidates ds key with
  | nil => simp
  | cons x xs => cases xs <;> simp

theorem member {ds : Modules α β} {key d} (hit : resolve ds key = some d) :
    d ∈ ds.flatten ∧ d.header.key = key := by
  have found : d ∈ candidates ds key := by simp [unique.mp hit]
  simpa only [candidates,List.mem_filter,decide_eq_true_eq] using found

theorem reorder {ds es : Modules α β} (perm : ds.flatten.Perm es.flatten) (key) :
    resolve ds key = resolve es key := by
  have eq : (candidates ds key).Perm (candidates es key) := perm.filter _
  have iff (d) : resolve ds key = some d ↔ resolve es key = some d := by
    rw [unique,unique]
    constructor
    · intro e
      rw [e] at eq
      exact List.perm_singleton.mp eq.symm
    · intro e
      rw [e] at eq
      exact List.perm_singleton.mp eq
  cases l : resolve ds key with
  | none =>
    cases r : resolve es key with
    | none => rfl
    | some x => have bad := l.symm.trans ((iff _).mpr r); cases bad
  | some d => exact ((iff _).mp l).symm

theorem applies {ds : Modules α β} {key d p actual n locals}
    (found : resolve ds key = some d)
    (entered : d.header.enter actual n = some locals) :
    (table ds key).map (fun b => b p actual n) = some (d.eval p locals n) := by
  simp [table,found,Definition.activate,entered]

theorem linked {ds : Modules α β} {p : Project α} (graph : p.table = table ds)
    {key d site args h n xs groups k j locals ys pos vs t l}
    (found : resolve ds key = some d)
    (inputs : Arguments p args h n xs groups k j)
    (entered : d.header.enter groups.flatten j = some locals)
    (body : Runs p (d.eval site locals j) k (j+1) ys (.ret pos vs) t l) :
    Runs p (invokeAt key site args) h n (xs ++ ys) (.normal vs) t l := by
  apply application inputs (body := d.activate)
  · simp [graph,table,found]
  · simpa [Definition.activate,entered] using body

end Production.Standard.General.Linking
