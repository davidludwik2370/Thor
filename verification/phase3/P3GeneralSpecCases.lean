import P3GeneralSpecOutcomes
import P3GeneralSpecBindings
import P3GeneralSpecDefaults
import P3GeneralSpecVisits
import P3GeneralSpecSorted
import P3GeneralSpecSelection
import P3GeneralSpecCustody

namespace Production.Standard.General.Spec.Cases
open PartC Source
set_option autoImplicit false

private def site (i : Nat) : Site := ("spec.thor",i,i+1)
private def intT := Ground.native "int"
private def intView := Ground.slice intT
private def mark (i : Nat) (skip : Bool) : Binder :=
  ⟨site i,if skip then "_" else "x",none,false,false⟩

-- A preceding expression consumes a slot. Only the first of the two
-- optional results is discarded. An expression after it retains its slot.
private def demands := [false,true,false,false].map fun b => (mark 1 b).demand
#guard ((parts demands [1,2,1]).bind (·[1]?)).any fun c =>
  c.positions.map Demand.discard == [true,false]
#guard (parts demands [1,2]).isNone

-- A copied record can replace an inline field. Copying its slice
-- header doesn't restore writable access to the referenced elements.
private def restricted := copiedAccess {mark 2 false with fixed := true} (fun _ => none)
#guard (restricted.copy [.field (site 3)]).isNone
#guard restricted.copy [.field (site 3),.backing,.item 0] == some (site 2)

private def head : Linking.Head Ground :=
  ⟨(site 0,[]),true,"odin",[],[⟨intT,none⟩]⟩
#guard (delivery head false .expression).isSome
#guard (delivery head false .falls).isNone
#guard (delivery {head with pureFn := false} false .expression).isNone
#guard (delivery head true .explicit).isNone

-- A same-spelling global is not a dependency on a formal. A resolved
-- runtime capture is still forbidden on an explicit override.
private def helper : Defaults.Literal :=
  ⟨site 4,false,[.earlier (site 1) "$T"],[],[.global (site 8,[])]⟩
#guard Defaults.signatureOK helper
#guard !Defaults.signatureOK {helper with results := [.earlier (site 2) "$U"]}
#guard !Defaults.signatureOK {helper with body := [.runtime (site 3)]}
#guard !Defaults.signatureOK {helper with inputs := [.independent (site 1)]}

-- Growing a dynamic array can extend a forward traversal. A copied
-- slice and an already-started reverse traversal keep their extents.
#guard Visits.indexAt .current false 2 3 2 == some 2
#guard Visits.indexAt .saved false 2 3 2 == none
#guard Visits.indexAt .current true 2 3 0 == some 1
#guard Visits.baseAt ⟨10,2⟩ 20 .savedBacking == 10

#guard !Sorted.compares 0 10
#guard !Sorted.compares 8 1
#guard Sorted.compares 8 2

private def big := Ground.native "Integer"
#guard NumericCopy.plan big .borrowed .direct == some .clone
#guard NumericCopy.plan big .fresh .direct == some .move
#guard NumericCopy.plan big .returnedSlot .direct == some .clone
#guard NumericCopy.plan big .returnedSlot .bareReturn == some .move
#guard NumericCopy.plan (.fixed 1 big) .read .direct == some .shallow
#guard NumericCopy.plan big .fresh .observe == some .transient
#guard !Operators.signatureLimit true (some 129)
#guard Operators.signatureLimit false (some 129)

private def native : Native :=
  ⟨fun _ => some intT,fun _ _ => True,Eq,fun _ => intT,
   fun t => if t == intT then some ⟨true,63⟩ else none,fun _ => none⟩
private def two := Supply.untyped (.scalar (.whole 2))
#guard Operators.select native "**" (some intT) two two == .literalPower
#guard Operators.select native "**" (some big) two two == .logical
#guard Operators.select native "**" none (.typed intT .value) two == .power
#guard Operators.select native "*" none two (.untyped (.text [])) == .times false
#guard Operators.select native "==" (some big) two two == .native

open Contexts
private def pair := demands.take 2
#guard (assignmentRhs pair [2]).any (fun cs => cs.map Expected.use == [.wholeAssignment])
#guard (assignmentRhs pair [1,1]).any (fun cs => cs.map Expected.use == [.ordinary,.ordinary])
#guard (assignmentRhs pair [2,0]).isNone
private def chosen := yielding ⟨.wholeAssignment,pair⟩ [intT,intT]
#guard chosen.any fun ctx => ctx.use == .ordinary &&
  (Contexts.optional ctx [intT,intT] (.native "bool") (.values [true,false])).isSome &&
  (Contexts.optional ctx [intT,intT] (.native "bool") (.values [false,true])).isNone &&
  (Contexts.optional ctx [intT,intT] (.native "bool") .expression).isSome

private def needle : Port := ⟨[.typed (.native "i8") .value],[]⟩
private def ints : Port := ⟨[.typed (.fixed 1 intT) .value],[]⟩
#guard (membership native (some 1) [needle,ints]).isNone
#guard (membership native (some 1) [⟨[two],[]⟩,ints]).isSome
#guard (membership native none [needle,ints]).isSome  -- Connect still checks the needle
#guard (element native (expected []) []).isNone
#guard element native (singleton (.value (some (.fixed 0 intT)))) [] == some intT

private def premises : Selection.ConstantsAt :=
  ⟨fun _ p => if p == site 0 then some (.constantBool false) else none,
   fun _ p => if p == site 1 then some intT else some big,
   fun _ _ => none,fun _ =>
    ⟨fun _ _ _ => false,fun b => ⟨"",[if b then 1 else 0],[]⟩,
      fun vs => vs.head?.any (fun x => x.bits == [1]),by intro b; cases b <;> rfl⟩⟩
private def env : Application.Conditions.Env := ⟨[],[],head.key⟩
-- A reached missing clause blocks selection. A false earlier clause
-- needs no answer for later sites, even for a negative membership.
#guard Selection.allowed premises env [.nativeBool (site 2)] == none
#guard Selection.allowed premises env [.nativeBool (site 0),.nativeBool (site 2)] == some false
#guard Selection.allowed premises env [.types true (site 1) [site 2]] == some true

-- The assignment permission originates at a single consumer. The same
-- widths in an ordinary operand list confer no such permission.
#guard Forms.grouped (.extension "emit-assignment") .assignment [⟨.assigning 2,3⟩]
#guard Forms.grouped (.extension "emit-assignment") .assignment
  [⟨.each [.place false true,.value (some intT) false],2⟩]
#guard !Forms.grouped (.extension "emit-assignment") .assignment
  [⟨.each [.place false false,.value (some intT) false],2⟩]
#guard !Forms.grouped (.extension "emit-assignment") .assignment [⟨.each [],0⟩]
#guard !Forms.grouped (.extension "optional-return") .optional
  [⟨.unwrap [intT] (.native "bool") .panic,1⟩]

-- A known nil target cannot dispatch. Unknown is different. A fatal
-- report cannot erase its caller's ordinary argument allocation.
#guard (Effects.dispatch (site 0) (some [])).isEmpty
#guard !(Effects.dispatch (site 0) none).isEmpty
#guard (Effects.reporting (site 2) .ensure [(site 1,.allocate)]).map Prod.fst ==
  [site 1,site 2]

-- An ordinary proc with a transitive allocator effect may run under
-- an explicit scratch demand, never under ordinary automatic folding.
private def allocating : Staging.Call := ⟨false,true,true,true,1,true,true,[.allocation]⟩
#guard Staging.schedule .aggressive false true .optional allocating == .retain
#guard Staging.schedule .required true true .explicitValue allocating == .execute .value
#guard Staging.schedule .override false true .explicitValue
  {allocating with effects := [.escapingWrite]} == .reject

-- The copied flag remembers the original call. Reusing the first slot
-- does not rebind the copy, even when the next result is also true.
private def flagSlot := slot (site 1,[]) false 5
private def otherSlot := slot (site 2,[]) false 5
private def issued : Agreement.Outcome := ⟨site 3,7,flagSlot,"ok",0,true⟩
private def copied := Contract.write (Contract.write (fun _ => none) flagSlot
  (some issued)) otherSlot (some issued)
private def overwritten := Contract.write copied flagSlot (some {issued with activation := 8})
#guard overwritten otherSlot == some issued
#guard overwritten flagSlot != some issued
#guard (Contract.write copied otherSlot none otherSlot).isNone

-- Even replacement by an empty range reports the displaced owners.
#guard Custody.edit [1,2,3] 1 1 [4] == some ([1,4,3],[2])
#guard Custody.edit [1,2,3] 1 2 [] == some ([1],[2,3])
#guard Custody.edit [1,2] 2 0 [3] == some ([1,2,3],[])
#guard (Custody.edit [1,2] 2 1 []).isNone

-- A binding consumes its entire initializer before the continuation.
-- No value-producing operand can be substituted for the statement.
private def bodyPort : Port := ⟨[],[]⟩
#guard (partition native (expected []) [Calculus.stmts 1] [bodyPort]).map
  (fun xs => xs.map (·.positions.length)) == some [0]
#guard (partition native (expected []) [⟨.expand [],1⟩] [bodyPort]).isNone
#guard Forms.grouped (.extension "binding-immutable") .bind
  [⟨.initialize [],0⟩,Calculus.stmts 1]
#guard !Forms.grouped (.extension "binding-immutable") .bind [⟨.initialize [],0⟩]

-- A selected compile-time alternative carries the expected types
-- and discard mask. Only parentheses preserve the skip-store permit.
private def sole : Expected := ⟨.wholeAssignment,pair⟩
#guard Forms.grouped (.extension "phase-switch") .stage [⟨.active,1⟩]
#guard !Forms.grouped (.extension "phase-switch") .stage [⟨.parentheses,1⟩]
#guard (partition native sole [⟨.active,1⟩] [bodyPort]).any fun xs =>
  xs.all fun x => x.use == .ordinary && x.positions.map Demand.discard == [false,true]
#guard (partition native sole [⟨.parentheses,1⟩] [bodyPort]).any fun xs =>
  xs.all fun x => x.use == .wholeAssignment

-- Static width zero is illegal. A dynamic slice always adds presence.
#guard Calculus.spreadWidth native intT (.slice intT) true == some true
#guard Calculus.spreadWidth native intT (.fixed 0 intT) true == none
#guard Calculus.spreadWidth native intT (.fixed 1 intT) true == some false

-- A type slot consumes no runtime value. A dynamic slot consumes
-- a value but cannot be used to specialize the next call.
private def token : Value := ⟨"type",[0],[]⟩
private def one : Value := ⟨"int",[1],[]⟩
private def slots : List Edge :=
  [⟨intT,.typeArg,[]⟩,⟨intT,.value,[]⟩,⟨intT,.constant,[]⟩]
#guard Calculus.slotValues (fun _ => token) slots [token,one] == some [some token,none,some one]
#guard (Calculus.slotValues (fun _ => token) slots [one]).isNone

-- A break caught by this switch or final fallthrough can resume
-- the enclosing block. Falling into another returning arm cannot.
private def halt : Calculus.Meaning := {produce := fun _ => Control.skip, access := [], stops := true}
private def nextArm := {halt with falls := [site 0]}
#guard Calculus.stopsAt (site 0) true [nextArm,halt]
#guard !Calculus.stopsAt (site 0) true [halt,nextArm]
#guard !Calculus.stopsAt (site 0) true [{halt with leaves := [site 0]}]
#guard !Calculus.stopsAt (site 0) false [halt]

-- A newly eligible dependency precedes the next unrelated unit.
#guard Raw.Startup.route [("a","b")] ["a","z","b"] == some ["b","a","z"]
#guard (Raw.Startup.route [("a","b"),("b","a")] ["a","b"]).isNone
private def stages : Raw.Startup.Stages := ⟨[(site 0,[])],(site 1,[]),[(site 2,[])]⟩
#guard stages.calls.map Prod.fst == [site 0,site 1,site 2]

open Calculus
#guard anonymous (.surface (.text false [])) true
#guard !anonymous (.surface (.text true [])) true
#guard !anonymous (.surface (.text false [])) false
#guard argumentAt (.surface (.odin "builtin:consume")) false 0 (.each [])
#guard !argumentAt (.structural (.bind [])) true 0 (.initialize [])
#guard argumentAt (.structural (.ternary bool)) true 2 (.each [])
#guard !argumentAt (.structural (.ternary bool)) true 0 (.each [])
#guard argumentAt (.branch (.switchOn none false [])) true 1 (.yielded [])
#guard !argumentAt (.branch (.switchOn none false [])) true 1 .statements
#guard !regionAt (.surface (.odin "builtin:outer")) (.each [])
#guard regionAt (.structural .loop) (.each [])
#guard regionAt (.structural .delay) .statements

end Production.Standard.General.Spec.Cases
