import P3GeneralSourceFields
import P3GeneralFoldRanks
import P3GeneralParameterUse

namespace Production.Standard.General.Source.Raw.Operand
open ThorFrontParse (Tree)
set_option autoImplicit false

-- Only a parser marker on this precise node gives the directive its
-- meaning. A written name that resembles a synthetic call stays ordinary.
def marker : Tree → Option Bool
  | .node h _ fs _ => fs.findSome? fun f =>
    if f.span != h.span then none else
    match f.tag with
    | "Run" => some true
    | "Runtime" => some false
    | _ => none

end Production.Standard.General.Source.Raw.Operand

/- A type-only call has no evaluation environment. Its actuals carry
   exact constants or selected output types, never values read from a
   runtime store. The same routing rule is used for evaluated calls. -/
namespace Production.Standard.General.Source.Raw.Types
open PartC (Site)
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

def Part.scalar : Part → Option Constant
  | .exact x => some x
  | _ => none

def Part.known : Part → Option Ground
  | .predicate => some ScalarOp.boolean
  | .exact x => x.type?
  | .value t | .tableValue t _ | .applied [⟨t,_⟩] _ => some t
  | .target h => some h.head.signature.key
  | _ => none

def Part.width : Part → Nat
  | .applied outputs _ => outputs.length
  | .expanded ts => ts.length
  | _ => 1

-- Loss of purity is one-way and applies only to the outer callable.
-- The parameter list, nested types, permissions and ABI stay invariant.
def passes (src : Signature Ground) (dest : Ground) :=
  src.key == dest || {src with pureFn := false}.key == dest

theorem permitted {src dest : Signature Ground} (yes : passes src dest.key) :
    dest.Accepts src := by
  simp only [passes,Bool.or_eq_true,beq_iff_eq,Signature.distinct] at yes
  rcases yes with rfl|rfl <;> simp [Signature.Accepts]

-- At an explicit port the immediate access promise may also be
-- discharged by the selected body. Neither a body check nor declaration
-- order breaks a tie. Keep exact matching for ordinary type comparison.
def portShape (src : Signature Ground) (dst : Ground) : Bool :=
  match dst with
  | .callable q abi ps rs =>
    passes (ParameterUse.bare src) (ParameterUse.bare ⟨q,abi,ps,rs⟩).key
  | _ => false

def Family.atPort (hs : List Prototype) (ty : Ground) : Option Prototype :=
  Reference.Surface.Opened.unique hs fun h => portShape h.head.signature ty

-- A procedure group as an argument has no inferred type of its own.
-- Only fix the target after the receiver supplies a complete signature.
def Family.atType (hs : List Prototype) (ty : Ground) : Option Prototype :=
  Reference.Surface.Opened.unique hs fun h => passes h.head.signature ty

private theorem picked {hs : List Prototype} {h} {test : Prototype → Bool}
    (ok : Reference.Surface.Opened.unique hs test = some h) :
    h ∈ hs ∧ test h ∧ ∀ k ∈ hs, test k → k = h := by
  unfold Reference.Surface.Opened.unique at ok
  split at ok <;> try contradiction
  rename_i _ eq
  cases ok
  have present := List.mem_filter.mp (eq ▸ List.mem_cons_self :
    h ∈ hs.filter test)
  refine ⟨present.1,present.2,fun k mem same => ?_⟩
  have hit : k ∈ hs.filter test :=
    List.mem_filter.mpr ⟨mem,same⟩
  rwa [eq,List.mem_singleton] at hit

theorem Family.matched {hs ty h} (ok : atType hs ty = some h) :
    h ∈ hs ∧ passes h.head.signature ty ∧
      ∀ k ∈ hs, passes k.head.signature ty → k = h := picked ok

theorem Family.portMember {hs ty h} (ok : atPort hs ty = some h) :
    h ∈ hs ∧ portShape h.head.signature ty ∧
      ∀ k ∈ hs, portShape k.head.signature ty → k = h := picked ok

def Part.accepts (x : Part) (wanted : List Ground) : Bool :=
  match x,wanted with
  | .target h,[t] => passes h.head.signature t
  | .family hs,[t] => (Family.atType hs t).isSome
  | .contextual check,[t] => check t
  | .exact v,[t] => (v.asType t).isSome
  | .applied rs _,ts => !rs.isEmpty && rs.map Result.type == ts
  | .expanded xs,ts => xs == ts
  | v,[t] => v.known == some t
  | _,_ => false

def fits (args : List Part) (wanted : List (List Ground)) :=
  args.length == wanted.length && (args.zip wanted).all fun (x,ts) => x.accepts ts

theorem positions {args wanted} (ok : fits args wanted) :
    args.length = wanted.length ∧ ∀ p ∈ args.zip wanted, p.1.accepts p.2 := by
  simpa [fits,List.all_eq_true] using ok

-- Only an actual call yields the ordered result list consumed by
-- result_type_of. Parentheses preserve it. A variable of the same type
-- or an ordinary aggregate expression is not a call.
def viewed (t : Ground) (cb : Option Prototype) : Part :=
  match cb with
  | some h => .procedure h
  | none => .type t

def inspect : List Part → Option Part
  | [.applied rs cb] => do
    guard ((Application.fields rs).map Prod.fst).Nodup
    let t ← Application.query rs
    let v := viewed t cb
    guard (v.ground == some t)
    return v
  | _ => none

theorem inspected {xs v} (ok : inspect xs = some v) :
    ∃ rs cb ty, xs = [.applied rs cb] ∧ rs ≠ [] ∧ Application.query rs = some ty ∧
      v.ground = some ty := by
  unfold inspect at ok
  split at ok
  · rename_i rs cb
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,ty,hit,_,matchesType,rfl⟩ := ok
    exact ⟨rs,cb,ty,rfl,by intro eq; rw [eq] at hit; contradiction,hit,by simpa [guard] using matchesType⟩
  · contradiction

def Part.selected : Part → Option Prototype
  | .target h => some h
  | .applied [r] (some h) => if r.type == h.head.signature.key then some h else none
  | _ => none

-- Recover the source operator before argument placement. A syntactic
-- comparison may also be the internal operation for a typed conversion,
-- so its lowered operator alone cannot decide. Preserve the runtime
-- term. The result has a default type but supplies no constant value.
def predicateSyntax := fold fun t (xs : Parts Bool) =>
  match (header t).kind with
  | "Paren" | "FieldValue" =>
    let key := if (header t).kind == "Paren" then "expr" else "value"
    ((child t key).bind (fun x => part xs x.span)).getD false
  | "Unary" | "Binary" => Constant.predicateOp (header t).op
  | _ => false

def Part.atArgument (node : Tree) (p : Part) : Part :=
  match p with
  | .value (.native "bool") => if predicateSyntax node then .predicate else p
  | _ => p

def argumentsAt (t : Tree) (args : List Part) : Option (List Part) := do
  let actuals ← group t "args"
  guard (actuals.length == args.length)
  return (actuals.zip args).map fun (node,p) => p.atArgument node

def Part.supplied : Part → Option (List Supplied)
  | .predicate => some [.predicate]
  | .applied [r] h => some [.value r.type h]
  | .applied rs _ => some (rs.map fun r => .value r.type none)
  | .expanded ts => some (ts.map fun t => .value t none)
  | .family hs => some [.contextual fun ty => (Family.atPort hs ty).isSome]
  | .contextual check => some [.contextual check]
  | .exact v => some [.constant v]
  | .value t | .tableValue t _ => some [.value t none]
  | .target h => some [.value h.head.signature.key (some h)]
  | .procedure h => do
    let t ← (Part.procedure h).ground
    return [.type t (some h)]
  | x => do return [.type (← x.ground) none]

def Supplied.witness : Supplied → Option Ground
  | .predicate => some ScalarOp.boolean
  | .elements ty _ => ty.map Ground.slice
  | .type .. | .contextual .. => none
  | .value t _ => some t
  | .constant x => some x.defaultType

def Supplied.matchesType (t : Ground) : Supplied → Bool
  | .predicate => t == ScalarOp.boolean
  | .elements _ check => match t with | .slice e => check e | _ => false
  | .type .. => false
  | .contextual check => check t
  | .value ty (some h) => ty == h.head.signature.key && passes h.head.signature t
  | .value ty none => ty == t
  | .constant x => (x.asType t).isSome

def Scheme.groups (g : Scheme) (u : Frontend.Unit) (t : Tree) (args : List Part) :
    Option Rest.Placement := do
  let actuals ← group t "args"
  guard (actuals.length == args.length)
  let written ← (actuals.zip args).mapM fun (x,p) => Direct.argument u x p.width
  let src := Invocation.mk (← spelling u (← child t "callee")) (written.map Prod.snd)
  return (← Rest.groupAt t g.names g.rest src).1

-- A call can still acquire a compile-time value, e.g. through
-- #run or optional evaluation of a pure fn. Until staging settles
-- that question, a result type alone cannot disqualify a constant
-- overload. A cast folded to an exact value is already settled.
def containsCall := fold fun node (xs : Parts Bool) =>
  (header node).kind == "Call" || xs.any Prod.snd

def Scheme.waiting (g : Scheme) (t : Tree) (args : List Part) (placed : Rest.Placement) :
    Option (List Nat) := do
  if g.valuePorts.isEmpty then return []
  let nodes ← group t "args"
  guard (args.length == nodes.length && placed.args.length == nodes.length)
  return (((nodes.zip args).zip placed.args).zipIdx).filterMap fun (((node,p),r),i) =>
    if r.positions.any g.valuePorts.contains && p.scalar.isNone && containsCall node then some i
    else none

def Scheme.ready (g : Scheme) (t : Tree) (args : List Part) (placed : Rest.Placement) :=
  (g.waiting t args placed).map List.isEmpty

def Scheme.route (g : Scheme) (u : Frontend.Unit) (t : Tree) (args : List Part) :
    Option (List (Nat × Supplied)) := do
  let placed ← g.groups u t args
  guard (← g.ready t args placed)
  let rows ← Application.place (placed.args.map Written.positions) (← (← argumentsAt t args).mapM Part.supplied)
  let some b := placed.bundle | return rows
  let (rest,fixed) := rows.partition fun r => b.member g.names.length r.1
  -- Only the first element contributes a witness. All remaining
  -- operands must fit the same type after substitution.
  let first ← rest.head?
  guard (first.1 == b.slot && rest.length == b.count)
  return (b.slot,.elements first.2.witness (fun e => rest.all fun x => x.2.matchesType e)) :: fixed

theorem Scheme.unsettled {g : Scheme} {u t args placed}
    (mapped : g.groups u t args = some placed)
    (pending : g.ready t args placed = some false) :
    g.route u t args = none := by
  simp [route,mapped,pending,guard]

-- Erase whole arguments only. A runtime pack must contribute every
-- result exactly once even if earlier type arguments were omitted.
def retained (erased : List Nat) (group : List Nat) : Option (Option (List Nat)) := do
  if group.isEmpty then return some []
  if group.all erased.contains then
    guard (group.length == 1)
    return none
  guard (!group.any erased.contains)
  return some (group.map fun i => i - (erased.filter (· < i)).length)

-- An erased argument still occupies its original position during
-- selection. Retain its source and kind until the instance is known.
-- Scoring and activation use precisely the same renumbered slots.
structure Delivery where
  node : Tree
  pos : Site
  actual : Part
  slots : List Nat ⊕ Nat

def Scheme.plan (g : Scheme) (u : Frontend.Unit) (t : Tree) (args : List Part)
    (x : Instance) : Option (List Delivery × Option Rest.Bundle) := do
  let ns ← group t "args"
  let placed ← g.groups u t args
  guard (placed.args.length == ns.length && ns.length == args.length)
  let rows ← ((ns.zip args).zip placed.args).mapM fun ((node,arg),row) => do
    let (siteAt,_) ← Direct.argument u node arg.width
    let slots ← match ← retained x.erased row.positions with
      | some xs => pure (Sum.inl xs)
      | none => do
        let [i] := row.positions | none
        pure (Sum.inr i)
    return Delivery.mk node siteAt (arg.atArgument node) slots
  let bundle := placed.bundle.map fun b =>
    {b with slot := b.slot - (x.erased.filter (· < b.slot)).length}
  return (rows,bundle)

open Resolved.Core (Item) in
def omittedAt (head : Linking.Head Ground) (fills : List (Site × Item))
    (args : List (Site × List Nat)) (bundle : Option Rest.Bundle) :
    Option (List (Nat × Item)) := do
  let used := args.flatMap Prod.snd
  let width := head.inputs.length + ((bundle.map Rest.Bundle.count).getD 1 - 1)
  guard (used.Nodup && used.all (· < width))
  (head.inputs.zipIdx.filter fun p => !used.contains p.2).mapM fun (param,i) => do
    return (i,← (Rest.defaults head fills).lookup param.binder)

-- A procedure group has no preferred member before seeing the actual
-- inputs. Keep the declaration key distinct from the call's spelling.
namespace Family

def assemble (xs : List Part) : Option Part := do
  let members : List Alternative ← xs.mapM fun x => match x with
    | .target h => some (Sum.inl h)
    | .generic g => some (Sum.inr g)
    | _ => none
  guard (!members.isEmpty && decide (members.map memberSite).Nodup)
  -- A name or a result type alone cannot distinguish two concrete
  -- overloads. A generated signature can coincide with a concrete one.
  let targets : List Prototype := members.filterMap fun a => match a with
    | .inl h => some h
    | .inr _ => none
  let ins : List (List Ground) := targets.map fun h => h.head.inputs.map (·.param.type)
  guard (decide ins.Nodup)
  return if members.length == targets.length then .family targets else .mixed members

-- Scalar distance follows Odin 8169255. At a fixed number of supplied
-- ports maximizing the score minimizes the sum of squared distances.
-- Fit checks come first, including constant representability.
def comparable (t : Ground) :=
  ScalarOp.number t || t == .native "string" || t == .native "bool"

def distance (v : Constant) (t : Ground) : Nat :=
  if v.type?.isSome then 0 else if t == v.defaultType then 1
  else if (ScalarOp.fixedWidth t).isSome || t == .native "int" then
    if v.defaultType == .native "int" then 2 else 3
  else if v.defaultType == .native "f64" then 2 else 3

def cost (p : Part) (ts : List Ground) : Nat :=
  match p,ts with
  | .predicate,[_] => 1
  | .exact v,[t] => (distance v t)^2
  | _,_ => 0

def decidableInput : Part → Bool
  | .predicate => true
  | .exact (.contextual none _) => false
  | .exact c => comparable c.defaultType
  | .applied rs _ => !rs.isEmpty && rs.all fun r => comparable r.type
  | .expanded ts => ts.all comparable
  | .value t => comparable t
  | _ => false

abbrev Candidate := Names.Eligible (Direct × Option Prototype)

def rankable (h : Prototype) : Bool :=
  let .mk head defaults .. := h
  (Rest.position (head.inputs.map (·.param.variadic))).isSome &&
    defaults.all fun d => (Resolved.Core.Early.encode [d.2]).length == 1

def comparableHead (h : Prototype) : Bool :=
  rankable h && h.head.inputs.all fun p => !p.param.variadic && comparable p.param.type

-- The syntactic call can be routed without deciding every implicit
-- conversion. Keep the scalar-only predicates above for diagnostics
-- that require a *complete* decision at an individual port.
def routable : Part → Bool
  | .exact (.typed ..) | .value _ | .tableValue .. | .target _ => true
  | .applied rs _ => !rs.isEmpty
  | .expanded _ => true
  | p => p.ground.isSome || decidableInput p

-- A difference in a Thor permission or purity flag need not change
-- native identity. Follow that uncertainty through structural types.
-- Nominal declarations keep their original binder through aliases.
mutual
  def mayCoincide : Ground → Ground → Bool
    | .native x,.native y => x == y
    | .declared k,.declared l => k.1 == l.1
    | .slice a,.slice b | .dynamic a,.dynamic b => mayCoincide a b
    | .fixed n a,.fixed m b => n == m && mayCoincide a b
    | .pointer p a,.pointer q b => p == q && mayCoincide a b
    | .map k a,.map l b => mayCoincide k l && mayCoincide a b
    | .set k,.set l | .map k _,.set l | .set k,.map l _ => mayCoincide k l
    | .callable _ _ ps rs,.callable _ _ qs ss => sameInputs ps qs && sameOutputs rs ss
    | .aggregate ..,.aggregate ..
    | .set _,_ | _,.set _ => true
    | _,_ => false

  private def sameInputs : List (Parameter Ground) → List (Parameter Ground) → Bool
    | [],[] => true
    | ⟨a,_,_,_⟩::xs,⟨b,_,_,_⟩::ys => mayCoincide a b && sameInputs xs ys
    | _,_ => false

  private def sameOutputs : List Ground → List Ground → Bool
    | [],[] => true
    | x::xs,y::ys => mayCoincide x y && sameOutputs xs ys
    | _,_ => false
end

-- none excludes the port. A number only bounds the squared cost
-- from below. It never licenses a conversion. Keep subtype/union
-- paths open, including projections through a pointer to a record.
def typedFloor (src dst : Ground) : Option Nat :=
  if src == dst || mayCoincide src dst then some 0 else
  match src,dst with
  | .declared _,_ | .aggregate ..,_ | .pointer _ (.declared _),_
  | .pointer _ (.aggregate ..),_ | _,.declared _ | _,.native "any" => some 1
  | .pointer ..,.native "rawptr" => some 25
  | .pointer ..,.pointer .. | .callable ..,.callable .. => some 1
  | _,.fixed .. => some 36
  | _,_ => none

def packFloor (xs ts : List Ground) : Option Nat := do
  guard (xs.length == ts.length)
  return (← (xs.zip ts).mapM fun (a,b) => typedFloor a b).sum

def unsettled (p : Part) (ts : List Ground) : Option Nat := do
  match p,ts with
  | .expanded xs,_ => packFloor xs ts
  | .applied rs _,_ => packFloor (rs.map Result.type) ts
  | .value a,[b] | .exact (.typed a _),[b] => typedFloor a b
  | .target h,[b] => typedFloor h.head.signature.key b
  -- The value of a runtime typeid would need materialization.
  -- An exact type argument has a native lower bound of distance 4.
  | v,[.native "typeid"] => if v.ground.isSome then some (4^2) else none
  | .predicate,[b] | .exact _,[b] =>
    if comparable b then none else
    match b with
    | .fixed .. => some 36
    | .slice _ | .dynamic _ | .map .. | .pointer .. | .callable .. => none
    | _ => some 1
  | v,[.declared _] => if v.ground.isSome then some 0 else none
  | _,_ => none

-- Contextual construction (e.g. Integer from an untyped literal)
-- is available once the target is known. That does not establish a
-- conversion score while we are still choosing between targets.
def grade (p : Part) (ts : List Ground) : Option (Nat × Bool) := do
  if !p.accepts ts then return (← unsettled p ts,false)
  -- A procedure value supplied by name has the same rank as a
  -- variable of its type. An adaptation is a separate obligation.
  if let (.target h,[t]) := (p,ts) then
    if h.head.signature.key != t then return (0,false)
  if let (.exact c,[t]) := (p,ts) then
    if c.type?.isNone && !comparable t then return (0,false)
  return (cost p ts,true)

theorem accepted {p ts n} (ok : grade p ts = some (n,true)) : p.accepts ts := by
  cases h : p.accepts ts with
  | true => rfl
  | false => cases u : unsettled p ts <;> simp [grade,h,u] at ok

-- Compare losses from a perfect native score. Every candidate sees
-- the same number of supplied values, even when one written argument
-- crosses the boundary between fixed inputs and rest elements.
def omission (variadic : Bool) : Nat :=
  let role : Ranking.Grade := if variadic then .emptyRest else .fallback 0
  (-role.points).toNat

def surcharge (distance : Nat) :=
  (Ranking.weight distance - Ranking.weight distance true).toNat

theorem restScore {d : Nat} (bound : d ≤ 10) :
    Int.ofNat (d^2 + surcharge d) + Ranking.weight d true = Ranking.weight 0 := by
  rw [Nat.pow_succ,Nat.pow_one]
  simp [surcharge,Ranking.weight]
  have := Nat.mul_self_le_mul_self bound
  omega

theorem absent : omission true = 602 ∧ omission false = 1 := by decide

-- Ordinary elements have a bundle. A spread is one whole slice with
-- the variadic penalty. A slice supplied by label scores as a fixed
-- input. The route has already checked the placement of the ellipsis.
def restAt (route : Direct) (spread : Bool) (i : Nat) : Bool :=
  match route.bundle with
  | some b => b.member route.head.inputs.length i
  | none => spread && route.head.inputs[i]?.any (·.param.variadic)

def rowGrade (rest : Nat → Bool) (p : Part) (ts : List Ground) (slots : List Nat) :
    Option (Nat × Bool) := do
  let (loss,checked) ← grade p ts
  -- An exact literal occupies one port. All results in a pack already
  -- have types. For undecided conversions use only the minimum penalty.
  let extra := match p,ts with
    | .predicate,[_] => if checked then surcharge 1 else surcharge 0
    | .exact c,[t] => if checked then surcharge (distance c t) else surcharge 0
    | _,_ => surcharge 0
  return (loss + slots.countP rest * extra,checked)

theorem rowAccepted {rest p ts slots n} (ok : rowGrade rest p ts slots = some (n,true)) :
    p.accepts ts := by
  simp only [rowGrade,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨_,_,w,_,rfl⟩ := ok
  exact accepted w

structure Prospect where
  entry : Candidate
  checked : Bool

-- Route first. Sum over the written operands, including every result
-- of a multi-valued expression. A single impossible port rules out the
-- member even if some other conversion is undecided.
def rate (t : Tree) (args : List Part) (route : Direct)
    (cb : Option Prototype) : Option (Option Prospect) := do
  let head := route.head
  let ports := (← route.inputs).map fun row => row.map Prod.fst
  guard (args.length == ports.length && ports.length == route.written.length)
  let rest := restAt route ((header t).wire.roles.lookup "ellipsis").isSome
  let some scores := ((args.zip ports).zip route.written).mapM
      (fun ((p,ts),(_,slots)) => rowGrade rest p ts slots) | return none
  let missing ← route.omitted.mapM fun (i,_) => do
    return omission (← head.inputs[i]?).param.variadic
  let rank := (scores.map Prod.fst).sum + missing.sum
  return some ⟨⟨head.key,(route,cb),rank⟩,scores.all Prod.snd⟩

def consider (u : Frontend.Unit) (t f : Tree) (args : List Part)
    (h : Prototype) : Option (Option Prospect) := do
  let .mk head defaults _ cb := h
  let some route := Direct.route u t f (args.map Part.width) head defaults | return none
  rate t (← argumentsAt t args) route cb

-- A pending alternative matters even on a tie. Only a strictly
-- better checked candidate can make comparing it unnecessary.
def settle (xs : List Prospect) : Option (List Candidate) := do
  let ready := (xs.filter Prospect.checked).map Prospect.entry
  guard (xs.all fun x => x.checked || ready.any fun y => y.rank < x.entry.rank)
  return ready

theorem dominated {xs cs x} (closed : settle xs = some cs)
    (ok : Names.resolve cs = some x) (y : Prospect) (mem : y ∈ xs)
    (pending : y.checked = false) : x.rank < y.entry.rank := by
  simp only [settle,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at closed
  obtain ⟨_,checked,rfl⟩ := closed
  simp [guard,List.all_eq_true] at checked
  have better := checked y mem
  simp [pending] at better
  obtain ⟨z,hz,yes,lt⟩ := better
  exact Nat.lt_of_le_of_lt ((Names.unique ok).2.1 z.entry
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨hz,yes⟩))) lt

def candidates (u : Frontend.Unit) (t : Tree) (args : List Part)
    (hs : List Prototype) : Option (List Candidate) := do
  let f ← child t "callee"
  guard ((header t).kind == "Call" && (args.all routable && hs.all rankable))
  let xs ← hs.mapM (consider u t f args)
  settle (xs.filterMap id)

def select (u : Frontend.Unit) (t : Tree) (args : List Part) (hs : List Prototype) :=
  (candidates u t args hs).bind Names.resolve

theorem best {u t ps hs x} (ok : select u t ps hs = some x) :
    ∃ cs, candidates u t ps hs = some cs ∧ x ∈ cs ∧
      (∀ c ∈ cs, x.rank ≤ c.rank) ∧ (∀ c ∈ cs, x.rank = c.rank → x = c) := by
  obtain ⟨cs,all,chosen⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨cs,all,Names.unique chosen⟩

theorem examined {u t ps hs cs} (ok : candidates u t ps hs = some cs) :
    (∀ arg ∈ ps, routable arg) ∧ (∀ h ∈ hs, rankable h) := by
  simp only [candidates,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,checked,_⟩ := ok
  simp [guard,List.all_eq_true] at checked
  exact checked.2

-- Compare on a common nonnegative scale. A concrete declaration
-- has native preference zero, a generated value parameter adds two
-- points, and a type-only template loses one or two.
def bias (generated constant specialized : Bool) : Nat :=
  (2 - Ranking.prefer generated constant specialized).toNat

theorem scoreOrder (a b : Nat) (g c s h d t : Bool) :
    (a + bias g c s ≤ b + bias h d t) ↔
    (Ranking.prefer h d t - (b : Int) ≤ Ranking.prefer g c s - (a : Int)) := by
  have bound (x y z : Bool) : Ranking.prefer x y z ≤ 2 := by
    cases x <;> cases y <;> cases z <;> decide
  have lhs := bound g c s
  have rhs := bound h d t
  unfold bias
  omega

def charge (p : Prospect) (loss : Nat) :=
  {p with entry := {p.entry with rank := p.entry.rank + loss}}

-- The runtime signature alone has lost type and constant parameters.
-- Score those ports in source coordinates. Each plain type choice
-- costs one (distance one if supplied, one omitted default otherwise).
-- A constant callback must supply the exact declared function type.
def generated (u : Frontend.Unit) (t f : Tree) (args : List Part)
    (g : Scheme) (x : Trial) : Option Prospect := do
  guard (rankable x.signature)
  let d := x.instanceOf
  let (rows,bundle) ← g.plan u t args d
  let mut written := []
  let mut terms := []
  let mut loss := 0
  for row in rows do
    match row.slots with
    | .inl slots =>
      written := (row.pos,slots) :: written
      terms := row.actual :: terms
    | .inr i =>
      if let some param := d.constants.lookup i then
        let .target h := row.actual | none
        guard (h.head.signature.key == param.type)
      else if let some (_,v) := d.values.lookup i then
        let ty := Ground.native v.ty
        guard (ScalarInput.bind ty (← row.actual.scalar) == some v)
        let (n,true) ← grade row.actual [ty] | none
        loss := loss + n
      else guard row.actual.ground.isSome
  let .mk head fills _ cb := x.signature
  let placed := written.reverse
  let omitted ← omittedAt head fills placed bundle
  let route : Direct := ⟨site u t,Direct.nameSite u f,head,placed,omitted,none,bundle,[],false,[]⟩
  let p ← (← rate t terms.reverse route cb)
  let types := d.erased.length - d.constants.length - d.values.length
  return charge p (bias true (!d.constants.isEmpty || !d.values.isEmpty) g.specialized + types + loss)

-- Reuse the ordinary placement and scalar costs after inference. A
-- generic header is read at its declaration, using the original
-- written arguments. Discard only a definite placement failure, a
-- missing input, impossible projection, incompatible type or false constraint. In
-- particular, lack of a derivation for a pattern is not a mismatch.
def compareMember (u : Frontend.Unit) (t f : Tree) (args : List Part) :
    Alternative → Option (Option Prospect)
  | .inl h => do
    guard (rankable h)
    return (← consider u t f args h).map (charge · (bias false false false))
  | .inr g => do
    let some _ := g.groups u t args | return none
    let slots ← g.route u t args
    if !g.required.all (slots.map Prod.fst).contains then return none
    let some x ← g.prepare slots | return none
    if !x.enabled then return none
    return some (← generated u t f args g x)

def choices (u : Frontend.Unit) (t : Tree) (args : List Part)
    (hs : List Alternative) : Option (List Candidate) := do
  let f ← child t "callee"
  guard ((header t).kind == "Call" && args.all routable && decide (hs.map memberSite).Nodup)
  let xs ← hs.mapM (compareMember u t f args)
  settle (xs.filterMap id)

def pick (u : Frontend.Unit) (t : Tree) (args : List Part) (hs : List Alternative) :=
  (choices u t args hs).bind Names.resolve

-- Selection never supplies a new body. Look up the original template
-- by its declaration, independently of alias and source order.
def provider (hs : List Alternative) (x : Candidate) : Option Alternative :=
  hs.find? fun h => memberSite h == x.declaration.1

theorem minimum {u t ps hs x} (ok : pick u t ps hs = some x) :
    ∃ cs, choices u t ps hs = some cs ∧ x ∈ cs ∧
      (∀ c ∈ cs, x.rank ≤ c.rank) ∧ (∀ c ∈ cs, x.rank = c.rank → x = c) := by
  obtain ⟨cs,all,chosen⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨cs,all,Names.unique chosen⟩

end Family

-- Do not confuse the *result* of a conditional with a syntactic
-- application. Only grouping parentheses are transparent here.
def ungroup := fold (α := Option Tree) fun t xs =>
  if (header t).kind == "Paren" then role t xs "expr" else some t

def queryCall (t : Tree) : Option Tree := do
  guard ((header t).wire.roles.lookup "ellipsis").isNone
  let [arg] ← group t "args" | none
  let call ← ungroup arg
  -- Parser wrappers are not procedure calls, even though they use
  -- the same node kind. An operand inside a call may still be marked.
  guard ((header call).kind == "Call" && (Operand.marker call).isNone)
  return call

theorem ordinaryQuery {t call} (ok : queryCall t = some call) :
    (header call).kind = "Call" ∧ Operand.marker call = none := by
  simp only [queryCall,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,nodes,_,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨x,_,_,guarded,rfl⟩ := ok
  simpa [guard] using guarded

def applyAt (u : Frontend.Unit) (t : Tree) (callee : Part) (args : List Part) :
    Option Part := do
  guard ((header t).kind == "Call")
  if let .query := callee then
    let _ ← queryCall t
    return ← inspect args
  if let .generic g := callee then
    let chosen ← g.instantiate (← g.route u t args)
    return .applied (chosen.outputs.map Field.output) chosen.result
  if let .family hs := callee then
    let (c,cb) := (← Family.select u t args hs).data
    return .applied c.head.outputs cb
  if let .mixed hs := callee then
    let (c,cb) := (← Family.pick u t args hs).data
    return .applied c.head.outputs cb
  let .mk h fills _ result ← callee.selected
  let c ← Direct.route u t (← child t "callee") (args.map Part.width) h fills
  guard (fits args ((← c.inputs).map fun ps => ps.map Prod.fst))
  return .applied h.outputs result

theorem queryShape {u t args v} (ok : applyAt u t .query args = some v) :
    ∃ call rs cb ty, queryCall t = some call ∧ args = [.applied rs cb] ∧ rs ≠ [] ∧
      Application.query rs = some ty ∧ v.ground = some ty := by
  simp only [applyAt,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,node,written,meaning⟩ := ok
  obtain ⟨rs,cb,ty,only,yes,term,answer⟩ := inspected meaning
  exact ⟨node,rs,cb,ty,written,only,yes,term,answer⟩

theorem familyAnswer {u t args hs x}
    (ok : Family.select u t args hs = some x) :
    applyAt u t (.family hs) args = some (.applied x.data.1.head.outputs x.data.2) := by
  obtain ⟨cs,all,_⟩ := Family.best ok
  simp only [Family.candidates,bind,Option.bind_eq_some_iff] at all
  obtain ⟨_,_,_,checked,_⟩ := all
  have form : (header t).kind = "Call" := by
    simp [guard] at checked
    exact checked.1
  simp [applyAt,form,ok,guard]

theorem mixedAnswer {u t args hs x}
    (ok : Family.pick u t args hs = some x) :
    applyAt u t (.mixed hs) args = some (.applied x.data.1.head.outputs x.data.2) := by
  obtain ⟨cs,all,_⟩ := Family.minimum ok
  simp only [Family.choices,bind,Option.bind_eq_some_iff] at all
  obtain ⟨_,_,_,checked,_⟩ := all
  have form : (header t).kind = "Call" := by
    simp [guard] at checked
    exact checked.1
  simp [applyAt,form,ok,guard]

-- A successful static application entails checked actuals on the
-- ordinary call's own port layout. No argument value or call trace
-- is a premise. The same fact applies after a callback selection.
theorem routed {u t callee args v h fs ps r}
    (choice : Part.selected callee = some (.mk h fs ps r))
    (checked : applyAt u t callee args = some v) :
    v = .applied h.outputs r ∧
    ∃ f c ports, child t "callee" = some f ∧
      Direct.route u t f (args.map Part.width) h fs = some c ∧
      c.inputs = some ports ∧ fits args (ports.map fun row => row.map Prod.fst) := by
  have ordinary : callee ≠ .query := by intro eq; rw [eq] at choice; contradiction
  have fixed (g : Scheme) : callee ≠ .generic g := by intro eq; rw [eq] at choice; contradiction
  have fixedOnly (hs : List Alternative) : callee ≠ .mixed hs := by intro eq; rw [eq] at choice; contradiction
  have single (hs : List Prototype) : callee ≠ .family hs := by intro eq; rw [eq] at choice; contradiction
  simp only [applyAt,bind,Option.bind_eq_some_iff,Option.pure_def] at checked
  obtain ⟨_,_,selected,original,hit⟩ := checked
  rw [choice] at original
  cases original
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
  obtain ⟨f,atName,c,atCall,ports,inputs,_,ok,rfl⟩ := hit
  exact ⟨rfl,f,c,ports,atName,atCall,inputs,by simpa [guard] using ok⟩

-- The ordered signature is constructed only from the caller's placed
-- evidence. Its results cannot be supplied independently by a query.
theorem genericApplication {u t g args v}
    (ok : applyAt u t (.generic g) args = some v) :
    ∃ slots d, g.route u t args = some slots ∧ g.instantiate slots = some d ∧
      v = .applied (d.outputs.map Field.output) d.result := by
  simp only [applyAt,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,slots,placed,d,chosen,rfl⟩ := ok
  exact ⟨slots,d,placed,chosen,rfl⟩

-- The type of an operand is checked even when no enclosing term
-- will execute it. Constant expressions use the ordinary exact rules.
def operation (u : Frontend.Unit) (t : Tree) (xs : Children) : Option Part := do
  let (op,_,actuals) ← scalarForm Part.known Part.scalar u t xs
  guard (fits actuals (op.inputs.map fun x => [x]))
  if let (.select,.callable ..,[_,yes,no]) := (op.action,op.output,actuals) then
    let view ← yes.selected <|> no.selected
    guard (view.head.signature.key == op.output)
    -- A runtime choice supplies a callable interface, never a static
    -- procedure identity. Give it the site of the whole expression.
    return .target (view.bindAt (site u t))
  if op.inputs.any (fun t => (numberKind t).isSome) then
    if let some v ← evaluateNumeric op (actuals.map Part.scalar) then return .exact v
  return .value op.output

-- The package and symbol are the actual SDK entries. A project
-- collection with this spelling or a local shadow cannot opt into it.
def intrinsic (s : Universe) (e : Names.Entry) : Bool :=
  s.project.libraries.any fun m =>
    m.path == "thor:intrinsics" &&
    e.name == "result_type_of" && m.contents.active.any (·.site == e.site)

end Production.Standard.General.Source.Raw.Types
