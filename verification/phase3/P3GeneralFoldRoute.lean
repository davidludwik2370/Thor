import P3GeneralFoldInputs
import P3GeneralRowReplay
import P3GeneralFoldSyntax

namespace Production.Standard.General.Source.Sequence.Fold
open PartC Application Application.Callable
set_option autoImplicit false

-- Preserve the logical occurrence, including its original file and both
-- offsets. The source map interprets this identifier, not native struct
-- bytes or the position of a generated helper.
def metadata : Application.Metadata → Value
  | .expression text => Calls.Capture.stringValue text
  | .location (file,a,b) => ⟨"caller_location",
      ThorFrontResolve.spelling (toString a ++ ":" ++ toString b ++ ":" ++ file),[]⟩

def extras (f : Frame) (p : Site) (h : Header) : Option (List (Nat × Value)) := do
  let slots := f.args.flatMap Written.positions
  guard (slots.all fun i => h.inputs[i]?.any fun param => param.param.supplied.all (!·.1))
  let absent := h.inputs.zipIdx.filter fun (_,i) => !slots.contains i
  absent.mapM fun (formal,i) => do
    let v ← match formal.param.supplied with
      | some (_,what) => metadata <$> capture (f.origin p) f.width what
      | none => f.defaults.lookup formal.binder
    return (i,v)

def liftSlots {α β : Type} (g : α → β) (slots : List (Nat × α)) :=
  slots.map fun e => (e.1,g e.2)

def arrange (f : Frame) (p : Site) (h : Header) : Option (List (Option Value)) := do
  let rest ← extras f p h
  reorder (f.args.map Written.positions) (f.args.map Written.values) h.inputs.length (liftSlots some rest)

-- Captures come from the selected specialization. The source interface
-- can have an unrelated declaration with the same names.
def fromParent (pair : String × Value) :=
  "#up.".toList.isPrefixOf pair.1.toList

def captures (key : Callee) :=
  (key.2.filter fromParent).map fun pair => some pair.2

-- The interface determines omission, argument names and caller
-- expressions. The body may be a different generic specialization.
-- Only the selected body's key supplies its enclosing captures.
structure Routed (f : Frame) (p : Site) (h : Header) (a : Operands) (key : Callee) : Prop where
  values : arrange f p h = some a.args
  environment : a.captures = captures key

theorem arity {f p h a key} (ready : Routed f p h a key) :
    h.inputs.length = a.args.length := by
  have done := ready.values
  unfold arrange reorder at done
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
  simpa only [List.length_range] using (History.Origins.position eq).1

-- Routing is independent of the values. Change the representation
-- of every operand and default, and the same slots are still chosen.
theorem routedMap {α β : Type} (g : α → β) (ns : List (List Nat))
    (xs : List (List α)) (n : Nat) (rest : List (Nat × α)) :
    reorder ns (xs.map (List.map g)) n (liftSlots g rest) =
      (reorder ns xs n rest).map (List.map g) := by
  have placed : place ns (xs.map (List.map g)) = (place ns xs).map (liftSlots g) := by
    induction ns generalizing xs with
    | nil => cases xs <;> rfl
    | cons i tail ih =>
      cases xs with
      | nil => rfl
      | cons v more =>
        have zip : i.zip (v.map g) = liftSlots g (i.zip v) := by
          clear ih
          induction i generalizing v with
          | nil => rfl
          | cons a b hyp => cases v <;> simp [liftSlots] at hyp ⊢ <;> exact hyp _
        by_cases same : i.length = v.length
        · simp only [List.map_cons,place,List.length_map,same,guard,↓reduceIte,
            pure_bind,ih,zip]
          cases place tail more <;> simp [liftSlots]
        · simp [place,same,guard]; rfl
  have reads (all : List (Nat × α)) (is : List Nat) :
      is.mapM (fun i => (liftSlots g all).lookup i) =
        (is.mapM fun i => all.lookup i).map (List.map g) := by
    have look (i) : (liftSlots g all).lookup i = (all.lookup i).map g := by
      induction all with
      | nil => rfl
      | cons pair more ih =>
        simp only [liftSlots,List.map_cons,List.lookup] at ih ⊢
        cases i == pair.1 <;> simp [ih]
    induction is with
    | nil => rfl
    | cons a b ih =>
      rw [List.mapM_cons,List.mapM_cons,ih,look]
      cases all.lookup a <;> cases b.mapM (fun i => all.lookup i) <;> rfl
  unfold reorder
  rw [placed]
  cases place ns xs with
  | none => rfl
  | some slots =>
    have first : (liftSlots g (slots ++ rest)).map Prod.fst = (slots ++ rest).map Prod.fst := by
      simp [liftSlots,Function.comp_def]
    have plus : liftSlots g slots ++ liftSlots g rest = liftSlots g (slots ++ rest) := by
      simp [liftSlots]
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,plus,first,reads]
    have size : (liftSlots g (slots ++ rest)).length = (slots ++ rest).length := by simp [liftSlots]
    simp only [size,guard]
    split <;> rfl

-- With constant operand results, ordinary evaluation enters the
-- continuation with the very values supplied to the host.
theorem applied {f p h a key} (ready : Routed f p h a key)
    {m : Control.Project Value} {terms : List (List Nat × Control.Term Value)}
    (slots : terms.map Prod.fst = f.args.map Written.positions)
    {s n trace k j ys r t l parts vs} {resume : List Value → Control.Term Value}
    (evaluated : Control.Arguments m (terms.map Prod.snd) s n trace parts k j)
    (known : f.args.map Written.values = parts.map (List.map some))
    (pack : supplied a.args = some vs)
    (continued : Control.Runs m (resume vs) k j ys r t l) :
    ∃ rest, extras f p h = some rest ∧
      Control.Runs m (applyTo terms h.inputs.length rest resume) s n (trace ++ ys) r t l := by
  have done := ready.values
  unfold arrange at done
  obtain ⟨rest,used,reordered⟩ := Option.bind_eq_some_iff.mp done
  rw [known,routedMap] at reordered
  obtain ⟨values,routed,same⟩ := Option.map_eq_some_iff.mp reordered
  rw [← same] at pack
  have yes : supplied (values.map some) = some values := by
    clear pack routed same known evaluated
    unfold supplied
    induction values with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons,ih]
  have eq := Option.some.inj (yes.symm.trans pack)
  refine ⟨rest,used,writtenOrder evaluated ?_ continued⟩
  rw [slots,← eq]
  exact routed

-- Staged and ordinary calls share the same source declaration. A
-- callback uses its own declaration for defaults and spelling. The
-- implementation receives the resulting values strictly by position.
def supplies (d : Declaration) (call : Invocation) (p : Site) (a : Operands)
    (key : Callee := d.runtime.key) :=
  ∃ f, prepare d call = some f ∧ Routed f p d.runtime a key

-- These are already evaluated argument groups. Read the selected key
-- once at dispatch. Nil is handled by the caller's ordinary nil rule.
def pack (d : Declaration) (call : Invocation) (p : Site) (store : Shared)
    (key : Callee) : Option Operands := do
  let f ← prepare d call
  let values ← arrange f p d.runtime
  return ⟨store,values,captures key⟩

theorem packed {d call p} {a : Operands} {key} :
    pack d call p a.store key = some a ↔ supplies d call p a key := by
  constructor
  · intro made
    obtain ⟨f,ok,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨values,placed,same⟩ := Option.bind_eq_some_iff.mp made
    have eq : Operands.mk a.store values (captures key) = a := Option.some.inj same
    exact ⟨f,ok,placed.trans (congrArg (some ∘ Operands.args) eq),
      (congrArg Operands.captures eq).symm⟩
  · rintro ⟨f,read,args,env⟩
    simp [pack,read,args,← env]

theorem sourceArity {d call p a key} (ok : supplies d call p a key) :
    d.runtime.inputs.length = a.args.length := by
  obtain ⟨_,_,route⟩ := ok
  exact arity route

theorem enteredCallback {facts table cell d call p a k}
    (target : Callable.Formed facts table cell) (typed : cell.declared = d.runtime)
    (hit : cell.target = some k) (given : supplies d call p a k)
    {vs} (ready : supplied a.args = some vs) (n : Nat) :
    ∃ h locals, table k = some h ∧ h.key = k ∧ h.enter vs n = some locals ∧
      locals.map Linking.Input.value = vs ∧ locals.map Linking.Input.formal = h.inputs ∧
      a.captures = captures h.key := by
  obtain ⟨h,found,id,⟨_,_,same,_⟩,_⟩ := target k hit
  rw [typed] at same
  have count := congrArg List.length same
  simp only [ParameterUse.bare,Linking.Head.signature,List.length_map] at count
  have len := count.symm.trans ((sourceArity given).trans (History.Origins.position ready).1)
  have has : (h.enter vs n).isSome := by simp [Linking.Head.enter,len]
  obtain ⟨locals,record⟩ := Option.isSome_iff_exists.mp has
  obtain ⟨fs,values,_⟩ := Linking.passed record
  obtain ⟨_,_,routed⟩ := given
  exact ⟨h,locals,found,id,record,values,fs,by rw [id]; exact routed.environment⟩

end Production.Standard.General.Source.Sequence.Fold


