import P3GeneralSpecStructural

namespace Production.Standard.General.Spec.Calculus
open PartC Control Source Contexts
set_option autoImplicit false

-- Constants in an ordinary case label have already been typed in
-- the selector context. Dynamic comparisons retain their operand trees.
inductive Label (α : Type) where
  | condition (x : α)
  | exact (x : Value)
  | range (closed : Bool) (x y : Value)
  | compare (op : Choice.Relation) (x : α)
  | bounds (closed : Bool) (x y : α)

inductive Ending where
  | statement | yields | stops | keep
  deriving DecidableEq

structure Row (α : Type) where
  labels : List (Label α)
  ending : Ending
  body : List α

def Label.map {α β : Type} (f : α → β) : Label α → Label β
  | .condition x => .condition (f x)
  | .compare op x => .compare op (f x)
  | .bounds c x y => .bounds c (f x) (f y)
  | .range c x y => .range c x y
  | .exact x => .exact x

def Row.shape (r : Row Child) : Row Unit :=
  ⟨r.labels.map (Label.map (fun _ => ())),r.ending,r.body.map fun _ => ()⟩

def Label.args : Label Child → List Child
  | .condition x | .compare _ x => [x]
  | .bounds _ x y => [x,y]
  | _ => []

def Label.term (m : Machine) (env : Env) : Label Child → Choice.Pattern Value
  | .condition x => .condition (x.eval m env)
  | .compare op x => .dynamic op (x.eval m env)
  | .bounds c x y => .bounds c (x.eval m env) (y.eval m env)
  | .range c x y => .span c x y
  | .exact x => .exactValue x

def Row.parts (r : Row Child) := r.labels.flatMap Label.args ++ r.body

def Row.arm (r : Row Child) : Spec.Arm :=
  match r.ending with
  | .yields => .yields (r.body.map Child.raw)
  | .keep => .skipWrite
  | _ => .stops

def Row.groups (t : Ground) (ts : List Ground) (r : Row Child) : List Grouping :=
  let n := (r.labels.flatMap Label.args).length
  [dataAt (List.replicate n t),
   if r.ending == .yields then ⟨.yielded ts,r.body.length⟩ else stmts r.body.length]

def Row.ok (i : Input) (statement : Bool) (r : Row Child) :=
  operands i (r.labels.flatMap Label.args) ∧
  match r.ending,r.body with
  | .statement,[x] =>
    statement ∧ x.frame = {i.lex.operand.enter with breaks := i.site::i.lex.breaks, nextArm := some i.site}
  | .keep,[] => statement = false ∧ i.want.use = .wholeAssignment
  | .stops,[x] => statement = false ∧ x.meaning.stops ∧
      x.frame = {i.lex.operand.enter with nextArm := none, breaks := [], continues := []}
  | .yields,_ => statement = false ∧ r.body ≠ [] ∧ operands i r.body
  | _,_ => False

def Row.run (m : Machine) (env : Env) (r : Row Child) : Code :=
  match r.ending with
  | .yields => direct m env r.body
  | .keep => skip
  | .stops => .bind (Control.ordered (args r.body m env)) fun _ => Choice.bad
  | _ => Control.ordered (args r.body m env)

def table (m : Machine) (env : Env) (rs : List (Row Child)) :=
  rs.map fun r => (r.labels.map (Label.term m env),r)

-- The table has already passed admissibility. A fall from the last
-- row leaves the switch. An earlier one transfers into the next row.
def stopsAt (site : Site) (covered : Bool) (arms : List Meaning) :=
  covered && !arms.isEmpty &&
    arms.all (fun r => r.stops && !r.leaves.contains site) &&
    !(arms.getLast?.any fun r => r.falls.contains site)

def switchAt (m : Machine) (covered : Bool) (i : Input) (t : Ground) (x : Option Child)
    (rs : List (Row Child)) (ts : List Ground) : Meaning :=
  let rights := rs.foldr (fun r acc => if r.ending == .yields then
    (r.body.flatMap (·.meaning.access)).zipWith addRights acc else acc)
    (List.replicate ts.length clear)
  join (x.toList ++ rs.flatMap Row.parts) (fun env =>
    Choice.dispatch (m.domain t) i.site (x.map (fun y => y.eval m env))
      (table m env rs) (Row.run m env)
      (if ts.isEmpty then skip else trap i.site "unmatched enum value"))
    rights [] (rs.any (·.ending == .keep))
      (ts.isEmpty && stopsAt i.site covered (rs.flatMap fun r => r.body.map Child.meaning))

structure Tests where
  members : Ground → Option (List Value)
  labels : Ground → List (List (Label Unit)) → Prop
  status : Ground → Option (Optional.Status Value)
  render : Ground → Value → String
  text : Site → String
  name : Callee → String
  -- Unselected owned temporaries use the destructor of the producing
  -- operation. A borrowed header does not release its backing.
  retire : Site → Nat → Ground → Value → Code

def abandon (o : Tests) (x : Child) (ts : List Ground) (vs : List Value) : Code :=
  ((ts.zip vs).zipIdx).foldl (fun rest ((t,v),j) =>
    sequence (o.retire x.input.site j t v) rest) skip

def fill : List Bool → List Code → List (Option Code)
  | [],_ => []
  | false::ks,ys => none :: fill ks ys
  | true::ks,y::ys => some y :: fill ks ys
  | true::_,[] => [some Choice.bad]

def fallbackRights : List Bool → List Authority → List Authority
  | [],_ => []
  | false::ks,ys => clear :: fallbackRights ks ys
  | true::ks,y::ys => y :: fallbackRights ks ys
  | true::_,[] => []

def optionalAt (m : Machine) (o : Tests) (i : Input) (x : Child) (ts : List Ground)
    (t : Ground) (s : Optional.Status Value) (how : Failure) (ys : List Child) : Meaning :=
  let h := i.lex.head
  let run : Eval := fun env =>
    let prod := x.eval m env
    let clean := abandon o x ts
    match how with
    | .panic => Optional.panicOnError s prod i.site (o.text x.input.site) (o.name h.key) (o.render t)
    | .expression => Optional.run s prod values (fun vs _ => sequence (clean vs) (direct m env ys))
    | .values mask => Optional.run s prod values fun vs _ =>
        sequence (clean vs) (.bind (direct m env ys) fun defaults =>
          Optional.defaults m.blank (fill mask (defaults.map fun v => values [v])))
    | .propagate => Optional.propagate s prod i.site (h.outputs.dropLast.map (reload m i env)) clean
        fun v => match h.outputs.getLast? with
          | none => Choice.bad
          | some r => match address h env r with
            | some a => m.write i.site a v
            | none => if r.binder.isSome then Choice.bad else skip
  let success := x.meaning.access.dropLast
  let failure := ys.flatMap (·.meaning.access)
  let access := match how with
    | .values mask => success.zipWith addRights (fallbackRights mask failure)
    | .expression => success.zipWith addRights failure
    | _ => success
  join (x::ys) run access (match how with | .panic => [(i.site,.fatal)] | _ => [])

def optionalRule : Failure → Rule
  | .panic => .extension "optional-panic"
  | .propagate => .extension "optional-return"
  | _ => .extension "optional-list"

inductive Branch where
  | switchOn (subject : Option Ground) (partialEnum : Bool) (rows : List (Row Unit))
  | fall
  | unwrap (how : Failure)

inductive BranchAt (m : Machine) (o : Tests) : Clause Branch where
  | switchOn {i : Input} (x : Option Child) (t : Ground) (partialEnum : Bool)
      (rs : List (Row Child)) (ts : List Ground) :
      i.here.rule = (if ts.isEmpty then .extension "switch-compare" else .extension "switch-result") →
      (x = none → t = bool) → operands i x.toList →
      (∀ a ∈ x.toList, ∃ src, a.raw = [src] ∧ defaultOf m.types src = some t) →
      i.groups = dataAt (x.toList.map fun _ => t) :: rs.flatMap (Row.groups t ts) →
      (∀ r ∈ rs, Row.ok i ts.isEmpty r) →
      o.labels t (rs.map (·.shape.labels)) →
      Choice.admissible (m.domain t) x.isSome (!ts.isEmpty) false partialEnum
        (if x.isSome then o.members t else none) (table m [] rs) →
      (ts ≠ [] → armsFit m.types i.want (rs.map Row.arm) ts) →
      BranchAt m o (.switchOn (x.map fun _ => t) partialEnum (rs.map Row.shape))
        i (x.toList ++ rs.flatMap Row.parts) (ordinary ts) (switchAt m
          (rs.any (·.labels.isEmpty) || (x.isSome && !partialEnum && (o.members t).isSome)) i t x rs ts)
  | fall {i : Input} {target : Site} :
      i.here.rule = .extension "eval-exit" → i.groups = [] → i.lex.nextArm = some target →
      BranchAt m o .fall i [] [] {join [] (fun _ => .finish (.fall i.site target)) [] [] false true with falls := [target]}
  | unwrap {i : Input} {x : Child} {t : Ground} {ts : List Ground} {s : Optional.Status Value}
      (how : Failure) (ys : List Child) :
      i.here.rule = optionalRule how → i.groups = [⟨.unwrap ts t how,ys.length+1⟩] →
      operands i (x::ys) → x.raw = ordinary (ts ++ [t]) → o.status t = some s →
      (how = .propagate → i.lex.inDefer = false ∧
        (i.lex.head.outputs.getLast?.map Result.type) = some t) →
      BranchAt m o (.unwrap how) i (x::ys) (ordinary ts) (optionalAt m o i x ts t s how ys)

end Production.Standard.General.Spec.Calculus
