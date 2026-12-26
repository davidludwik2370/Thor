import ThorCompositionPilot
import translation_local_native

open ThorLocalTyping ThorComposition ThorCompositionPilot
open ThorLocalEmission (Runtime Effect)
open ThorLocalNative (bytes)
open LocalNativeTests (unit scope store summaries)
open ThorTyped (Config Interface Input)
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

namespace CompositionTests

def items : Site := (unit,5)
def calcSite : Site := (⟨2,3⟩,9)
def other : Site := (⟨2,4⟩,9)
def pairs : Site := (unit,11)
def extra : Bindings := [
  ("items",items,.values [viewTy]),("calculate",calcSite,.function [word] [word]),
  ("second",other,.function [word] [word]),("both",pairs,.function [word] [dyn,dyn])]
def env := scope extra
def cfg : Config := {}
def api : Interface := ⟨⟨1,1,1⟩,[⟨key items,.view false,⟨16,8⟩,none⟩],
  [key calcSite,key other],.int,⟨8,8⟩,⟨true,false,true⟩⟩
def mem : ThorSemantics.World :=
  {heap := {live := [false,true]}, cells := [(1,[3,7,12,17])]}
def normal : Input := ⟨[(key items,.slice ⟨⟨1,false⟩,1,2,false⟩)],mem,fun k n es =>
  .returns (if k == key calcSite then n + 1 + es.length else 2*n)⟩
def initial : World := ⟨⟨mem,[]⟩,none⟩
def both : Calls where
  signatureOf k := if k == key pairs then some [dyn,dyn] else none
  apply p k n w :=
    let record := w.state.events ++ [.call p k n]
    .ok {w with state.events := record} [.owner n.toNat,.owner (n.toNat+1)]
def rt : Runtime World Datum Nat :=
  ⟨⟨fun _ => .number 0,fun _ => id⟩,fun w => 10+w.state.events.length,
    fun id w => if id.1 == "b" then some (20+w.state.events.length) else none⟩
def facts (s : String) : ThorLocalHistory.Inputs :=
  ⟨true,[],rules (bytes s),accepts,fun _ _ => none,env,store extra,summaries (bytes s) env,
    ⟨0,none,"stem"⟩,[],[],[]⟩
def f (s : String) (input := normal) (c := cfg) (calls := both) :=
  family (bytes s) env c api input calls (ThorTyped.lower c)
def raw (s : String) := ThorLocalHistory.fresh (facts s) (bytes s) 0
def plan (s : String) (input := normal) (c := cfg) (calls := both) :=
  build (f s input c calls) (.active (raw s))

def demo := "value :> calculate(items[-1]);"
def multi := "a~, b~ :> both(calculate(items[-1]));"
def indexed := "x := items[-1];"

example : api.ok cfg && ThorTyped.accepts cfg api normal := by decide +kernel
example : key calcSite ≠ key other := by decide +kernel
example : (raw demo).isSome := by decide +kernel
example : (plan demo).isSome := by decide +kernel
example : (plan multi).isSome := by decide +kernel
example : (plan indexed).isSome := by decide +kernel

-- Inspect concrete results, including only finite projections of infinite
-- outputs. The preservation theorem itself relates the complete tails.
abbrev Shape := List (String × Datum) × List (String × Nat) × List ThorTyped.Event
def project : Option (Effect World Datum Nat) → Option Shape
  | some (.bind w stores pending) =>
    some (stores.map (fun z => (z.1.1.1,z.2)),pending.map (fun z => (z.1.1,z.2)),w.state.events)
  | _ => none
def pending := [(("prior",42),99)]
def target (s : String) (input := normal) (c := cfg) := do
  let p ← plan s input c
  ThorComposition.run rt p.output p.obs (f s input c) p.operands initial pending

def source (s : String) (input := normal) (c := cfg) := do
  let p ← raw s
  ThorLocalEmission.sourceRun rt (parts p.item.tree) p.obs.slots p.output.saves
    (f s input c).source initial pending

def value (s : String) := (project (target s)).map (·.1)
example : value demo = some [("value",.number 13)] := by decide +kernel
example : value indexed = some [("x",.number 12)] := by decide +kernel
example : value multi = some [("a",.owner 13),("b",.owner 14)] := by decide +kernel
example : (project (target multi)).map (·.2.1) =
    some [("b",23),("a",10),("prior",99)] := by decide +kernel

-- Exhibit actual derivations. A vacuous theorem about inputs that no
-- parsed declaration can meet would fail these examples.
def callAt (offset : Nat) : Expr :=
  .form (.op "Call" "" (offset,offset+20)) [.ref ("calculate",offset),
    .form (.op "Index" "" (offset+10,offset+19)) [.ref ("items",offset+10),
      .form (.op "Unary" "-" (offset+16,offset+18))
        [.form (.op "Literal" "integer" (offset+17,offset+18)) []]]]
def termAt (offset : Nat) : ThorTyped.Source.Expr :=
  .call ⟨0,offset,offset+20⟩ (key calcSite)
    (.index ⟨0,offset+10,offset+19⟩ false (.use (key items)) (.neg (.integer 1)))
def grouped := Expr.form (.op "Call" "" (10,36)) [.ref ("both",10), callAt 15]

def arguments (src : String) := (raw src).bind fun p =>
  (parts p.item.tree).initializers.mapM fun a => (group (bytes src) env a).map fun g =>
    (g.path,g.calleeKey,g.argument)
example : arguments demo =
    some [(⟨0,9,29⟩, key calcSite, .index ⟨0,19,28⟩ false (.use (key items)) (.neg (.integer 1)))] :=
  by decide +kernel
example : arguments multi = some [(⟨0,10,36⟩, key pairs, termAt 15)] := by decide +kernel

theorem spellsAt {src off}
    (digit : literal src "integer" (off+17,off+18) = some (.natural 1)) :
    Spells src env cfg api (callAt off) (.values [word]) (termAt off) .int := by
  unfold callAt termAt
  refine .call (m := .values [word]) (.skip (by change "calculate" ≠ "items"; decide) .first) ?_ rfl ?_ rfl rfl
  · refine .index (.items (writable := false) .first rfl)
      (.neg (.natural digit rfl) (m' := .values [intLiteral]) rfl) (by decide +kernel) ?_ rfl
    simp [pos,ThorTyped.Site.ok]
  · simp [pos,ThorTyped.Site.ok]

theorem plainOK : Supports (bytes demo) env cfg api both (callAt 9) :=
  .plain (spellsAt (by decide +kernel))
theorem pairOK : Supports (bytes multi) env cfg api both grouped :=
  .external (.skip (by decide) (.skip (by decide) (.skip (by decide) .first)))
    (by decide) rfl (spellsAt (by decide +kernel)) rfl rfl

theorem typedPairs : Total api both := by
  intro k ts sig p n w
  simp only [both] at sig
  split at sig
  · cases sig
    exact TypedPack.cons rfl (.cons rfl .nil)
  · contradiction

example (flag : Bool) :
    Ready (domain api) (facts demo) flag (f demo) (callAt 9) :=
  ready rfl (by decide +kernel) typedPairs (ThorTyped.Contexts.canonical cfg) plainOK
    ⟨[.fresh],by decide +kernel⟩
example (flag : Bool) :
    Ready (domain api) (facts multi) flag (f multi) grouped :=
  ready rfl (by decide +kernel) typedPairs (ThorTyped.Contexts.canonical cfg) pairOK
    ⟨[.fresh,.fresh],by decide +kernel⟩

-- Exact call results depend on earlier events, distinguishing a common
-- subexpression from two dynamic occurrences.
def repeated := "x, _, y : int > calculate(items[-1]), second(items[-2]), calculate(items[-1]);"
def nested := "x :> second((calculate(items[-1])));"
def mixed := "first, a~, b~, _ := calculate(items[-1]), both(items[-2]), second(items[-1]);"
example : value nested = some [("x",.number 26)] := by decide +kernel
example : value repeated = some [("x",.number 13),("y",.number 17)] := by decide +kernel
example : value mixed = some [("first",.number 13),("a",.owner 7),("b",.owner 8)] := by decide +kernel
example : value "x: int;" = some [("x",.number 0)] := by decide +kernel
example : (project (target repeated)).map (·.2.2.length) = some 6 := by decide +kernel
example : (plan demo).map (·.operands.length) = some 1 := by decide +kernel
example : (plan mixed).map (·.operands.length) = some 3 := by decide +kernel
example : (plan mixed).map (·.batch.length) = some 3 := by decide +kernel
example : (plan demo).map (·.output.file) = some (bytes "value := calculate(items[-1]);") :=
  by decide +kernel

def successes := [demo,multi,indexed,nested,repeated,mixed,"x: int;",
  "z := items[-0];","z :> items[-2];","x := calculate(items[-0x1]);"]
def modes : List Config := [cfg,{cfg with assertions := false},{cfg with checked := false},
                            {cfg with word := .w32}]
example : successes.all (fun text => modes.all (fun c =>
    let t := project (target text normal c)
    t.isSome && t == project (source text normal c))) := by decide +kernel

-- A trap or an infinite argument prevents invocation, later operands,
-- binding installation and registration of any new cleanup.
def aborting := "x, y, z := calculate(items[0]), second(items[-3]), calculate(items[-1]);"
def fails := {normal with oracle := fun _ _ _ => .traps}
def spins := {normal with oracle := fun _ _ _ => .spins}
def stream := {normal with oracle := fun _ n _ => .streams (fun j => n+j)}

inductive End where
  | stopped (site : ThorTyped.Site) (fault : ThorTyped.Fault) (es : List ThorTyped.Event)
  | returned (v : ThorTyped.Value) (es : List ThorTyped.Event)
  | infinite (es tail : List ThorTyped.Event)
  | wrong
  deriving DecidableEq

def last : Option (Effect World Datum Nat) → End
  | some (.leave 1 ⟨w,some (.stopped p f)⟩) => .stopped p f w.events
  | some (.leave 2 ⟨w,some (.returned v)⟩) => .returned v w.events
  | some (.diverge ⟨w,some (.diverges tail)⟩) => .infinite w.events (tail.prefixEvents 3)
  | _ => .wrong

def prefixLog : List ThorTyped.Event := [.call ⟨0,11,30⟩ (key calcSite) 7,.reply (key calcSite) 8]
def pairLog : List ThorTyped.Event := [.call ⟨0,15,35⟩ (key calcSite) 12]
example : last (target aborting) = .stopped ⟨0,39,48⟩ .bounds prefixLog := by decide +kernel
example : last (target aborting normal {cfg with checked := false}) =
    .stopped ⟨0,39,48⟩ .undefinedAccess prefixLog := by decide +kernel
example : last (target multi fails) = .stopped ⟨0,15,35⟩ .external pairLog := by decide +kernel
example : last (target multi spins) = .infinite pairLog [] := by decide +kernel
example : last (target multi stream) = .infinite pairLog
    [.output (key calcSite) 12,.output (key calcSite) 13,.output (key calcSite) 14] :=
  by decide +kernel
example : [fails,spins,stream].all (fun input => [multi,nested,repeated].all (fun text =>
    let stop := last (target text input)
    stop != .wrong && stop == last (source text input))) := by decide +kernel
example : last (target indexed normal {cfg with fromEnd := false}) =
    .stopped ⟨0,5,14⟩ .bounds [] := by decide +kernel

-- The adapter must retain an early return rather than deliver a normal
-- operand to the consumer. Source early-returns are added in 8.5.
example : last (match finish ⟨.returned (.num 5),initial.state⟩ one with
    | .leave k w => some (.leave k w)
    | _ => none) = .returned (.num 5) [] := by decide +kernel

-- Negative controls. Neither successful parsing nor target typing alone
-- establishes preservation.
def changed (emit : Emitter) := do
  let ff := family (bytes demo) env cfg api normal both emit
  let p ← build ff (.active (raw demo))
  ThorComposition.run rt p.output p.obs ff p.operands initial pending
def replaceKey : Emitter := fun e => match ThorTyped.lower cfg e with
  | .apply p _ arg => .apply p (key other) arg
  | t => t
def dropOffset : Emitter := fun e => ThorTyped.lower {cfg with fromEnd := false} e
def duplicate : Emitter := fun e =>
  let t := ThorTyped.lower cfg e
  .branch (.between .le false t (.word 0) (.word 30)) t t
example : (changed (fun _ => .constant false)).isNone := by decide +kernel
example : (project (changed replaceKey)).map (·.1) = some [("value",.number 24)] := by decide +kernel
example : (project (changed duplicate)).map (·.1) = some [("value",.number 15)] := by decide +kernel
example : last (changed dropOffset) = .stopped ⟨0,19,28⟩ .bounds [] := by decide +kernel

def observe (emit : Emitter) :=
  let result := ThorTyped.Odin.eval cfg normal (emit (termAt 9)) initial.state
  let val := match result.result with | .normal v => some v | _ => none
  (val,result.state.events)

theorem excludes {emit : Emitter}
    (different : observe emit ≠ observe (ThorTyped.lower cfg)) : ¬ Bridge cfg emit := by
  intro law
  apply different
  unfold observe
  rw [law.actions,(ThorTyped.Contexts.canonical cfg).actions]

example : ¬ Bridge cfg replaceKey := excludes (by decide +kernel)
example : ¬ Bridge cfg dropOffset := excludes (by decide +kernel)
example : ¬ Bridge cfg duplicate := excludes (by decide +kernel)
example : (plan multi normal cfg {both with signatureOf := fun _ => none}).isNone :=
  by decide +kernel
example : (plan multi normal cfg {both with signatureOf := fun _ => some [dyn]}).isNone :=
  by decide +kernel
example : (plan multi normal cfg {both with signatureOf := fun _ => some [word,dyn]}).isNone :=
  by decide +kernel

def corrupt : Calls := {both with apply := fun _ _ _ w => .ok w [.owner 1,.number 5]}
example : ¬ Total api corrupt := by
  intro bad
  have xs : TypedPack (domain api).has [.owner 1,.number 5] [dyn,dyn] :=
    bad (key pairs) [dyn,dyn] rfl ⟨0,0,1⟩ 1 initial
  cases xs with
  | cons _ rest =>
    cases rest with
    | cons wrong _ =>
      change dyn = word at wrong
      contradiction

-- A declaration result is an ordered effect, including registrations.
def reorder (text : String) (reverse drop : Bool) := do
  let p ← plan text
  let cs := if reverse then p.operands.reverse else p.operands
  let out := if drop then {p.output with saves := [], defers := []} else p.output
  ThorComposition.run rt out p.obs (f text) cs initial pending
example : project (reorder mixed true false) ≠ project (source mixed) := by decide +kernel
example : project (reorder multi false true) ≠ project (source multi) := by decide +kernel
example : (project (reorder multi false true)).map (·.1) = value multi := by decide +kernel

-- A closer value hides a callable even if the global signature still exists.
def hidden := {env with here := [("calculate",(unit,71),.values [word])]}
example : (read (bytes demo) hidden (callAt 9)).isNone := by decide +kernel
example : (read (bytes demo) env (callAt 9)) = some (termAt 9) := by decide +kernel
example : (group (bytes multi) env grouped).map (·.calleeKey) = some (key pairs) := by decide +kernel
example : (plan "x := both(items[-1]);").isNone := by decide +kernel
example : (plan "a, b := calculate(items[-1]);").isNone := by decide +kernel
example : (plan "x := calculate(unknown[-1]);").isNone := by decide +kernel
example : (build (f demo) .inactive).isNone := by decide +kernel
example : (build (f demo) (.active none)).isNone := by decide +kernel

end CompositionTests

namespace CompositionTests
open ThorLocalNative LocalNativeTests
-- Use real source offsets, packet rows, binding sites and operand spans
-- from the native test. The Python side compares the complete delivery,
-- including the concrete helper's normalization, location and argument.
def replayCall (src : ThorInput.Bytes) (start : Nat) (ctx : Context) (bs : Bindings)
    (_fs : Factories) (_suffix : String) (observed : Evidence)
    (wanted : List (String × Int)) : Bool := (do
  let itemSite := (← bs[1]?).2.1
  let procSite := (← bs[0]?).2.1
  let slots := api.params.map fun slot => {slot with key := key itemSite}
  let h := {api with params := slots, imports := [key procSite]}
  let input := {normal with args := normal.args.map fun arg => (key itemSite,arg.2),
                            oracle := fun _ n _ => .returns (n+1)}
  guard (h.ok cfg && ThorTyped.accepts cfg h input)
  let skip := ((← ThorLocalEmission.tokensAt src 0).takeWhile (·.pos < start)).length
  let s := scope bs
  let p ← lower (rules src) accepts (fun _ _ => none) s (store bs) (summaries src s) src skip ctx
  guard (p.packet = observed.packet ∧ p.resolver = observed.resolver)
  let g := family src s cfg h input both (ThorTyped.lower cfg)
  let cs ← schedule g p.item p.obs
  let targetResult ← project (ThorComposition.run rt p.output p.obs g cs initial pending)
  let srcResult ← project (ThorLocalEmission.sourceRun rt (parts p.item.tree) p.obs.slots []
    g.source initial pending)
  return targetResult == srcResult && targetResult.1 == wanted.map (fun z => (z.1,.number z.2))
  : Option Bool).getD false
end CompositionTests

namespace CompositionTests

-- Exercise a genuine, type-preserving replacement below a call and an
-- index. The original and replacement terms must actually differ.
def wrapWord : ThorTyped.Odin.Term → ThorTyped.Odin.Term
  | .word n => .branch (.constant true) (.word n) (.word n)
  | term => term
theorem wordLaw : ThorTyped.Contexts.TargetLaw cfg wrapWord where
  types h e := by
    cases e <;> try rfl
    rename_i n
    cases eq : cfg.fits n <;> simp [wrapWord,ThorTyped.Odin.infer,eq,guard]
  exits e := by cases e <;> rfl
  registers e := by cases e <;> rfl
  actions i e := by cases e <;> rfl
def alternate : Emitter := fun x =>
  ThorTyped.Contexts.odin (fun _ => wrapWord) []
    (ThorTyped.lower cfg (ThorTyped.Contexts.thor (fun _ => id) [] x))
theorem alternateLinked : Bridge cfg alternate :=
  replacement (before := fun _ => id) (after := fun _ => wrapWord)
    (fun _ => ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩) (fun _ => wordLaw)
example : alternate (termAt 9) ≠ ThorTyped.lower cfg (termAt 9) := by decide +kernel
example : project (changed alternate) = project (target demo) := by decide +kernel
example (flag : Bool) : Ready (domain api) (facts multi) flag
    (family (bytes multi) env cfg api normal both alternate) grouped :=
  ready rfl (by decide +kernel) typedPairs alternateLinked pairOK ⟨[.fresh,.fresh],by decide +kernel⟩

-- Two absent shapes must not count as a successful comparison.
def unknown := (raw demo).bind fun p =>
  let obs := {p.obs with valueFacts := [⟨.values [],[]⟩]}
  let ff := {f demo with inspect := fun _ => none}
  schedule ff p.item obs
example : unknown.isNone := by decide +kernel
end CompositionTests
