import ThorExpressionSlots
import translation_composition_local

open ThorExpressions
open ThorExpressionOps (Op perform)
open ThorLocalTyping (atom boolean intLiteral)
open ThorScalarOps (width)
open ThorFrontInfer (Ty)
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

namespace ExprTests
def i8 := atom "i8"
def u8 := atom "u8"
def flag (b : Bool) := [bit b]
def n (x : Int) (t := i8) : Value := ⟨t,[x]⟩
def lib : ThorValues.MathPow := fun bits x y => bits + x*2 + y

def result (op : Op) (args : List (List Int)) :=
  (perform true .w64 lib op args).toOption

example : result (.cast i8 u8) [[-1]] = some [[255]] := by decide +kernel
example : result (.implicitInt intLiteral u8) [[-1]] = none := by decide +kernel
example : result (.implicitInt i8 u8) [[42]] = none := by decide +kernel
example : result (.binary i8 i8 .pow) [[2],[7]] = some [[-128]] := by decide +kernel
example : result (.binary i8 i8 .pow) [[2],[-1]] = none := by decide +kernel
example : result (.binary i8 i8 .div) [[5],[0]] = none := by decide +kernel
example : result (.negateBool) [[0]] = some [[1]] := by decide +kernel
example : result (.relation i8 .ge) [[-2],[-2]] = some [[1]] := by decide +kernel
example : result (.unary i8 .complement) [[-2]] = some [[1]] := by decide +kernel

-- Do not truncate several cells into one or conflate zero results with
-- one result whose payload is empty.
example : ThorExpressionOps.attach [i8] [] = none := by decide +kernel
example : ThorExpressionOps.attach [] [[]] = none := by decide +kernel
example : ThorExpressionOps.attach [i8] [[]] = some [⟨i8,[]⟩] := by decide +kernel
example : result (.unpack i8 [u8,i8] [1,2]) [[7,8,9]] = some [[7],[8,9]] := by decide +kernel
example : result (.unpack i8 [u8,i8] [1,2]) [[7,8]] = none := by decide +kernel
example : result (.unpack i8 [u8,i8] [1,1]) [[7,8,9]] = none := by decide +kernel
example : result (.pack (.wrap "[2]" i8) i8 2 1) [[7],[8]] = some [[7,8]] := by decide +kernel
example : result (.pack (.wrap "[2]" i8) i8 2 1) [[7,8],[]] = none := by decide +kernel
example : result (.fields (atom "Pair") [some (· + ·),none,some (· - ·)])
    [[3,4],[5,6]] = some [[8,-2]] := by decide +kernel
example : result (.fields (atom "Pair") [some (· + ·)]) [[3,4],[5]] = none := by decide +kernel
example : result (.concat (.wrap "[0]" i8) (.wrap "[2]" i8) (.wrap "[2]" i8) 1)
    [[],[7,8]] = some [[7,8]] := by decide +kernel
example : result (.selectResults [i8,u8,i8] [true,false,true]) [[1],[2],[3]] =
    some [[1],[3]] := by decide +kernel
example : result (.selectResults [i8,u8,i8] [true,false]) [[1],[2],[3]] = none := by decide +kernel
example : result (.repeatString (atom "string") intLiteral 4 true) [[2],[65,66]] =
    some [[65,66,65,66]] := by decide +kernel
example : result (.repeatString (atom "string") intLiteral 3 false) [[65,66],[2]] = none := by decide +kernel
example : result (.repeatString (atom "string") intLiteral 0 false) [[],[99]] = some [[]] := by decide +kernel
example : result (.repeatString (atom "string") intLiteral 99 false) [[],[-1]] = none := by decide +kernel
example : result (.stringPlus (atom "string")) [[65],[0,66]] = some [[65,0,66]] := by decide +kernel
example : result (.has i8 (.wrap "[]" i8) true) [[7],[]] = some [[1]] := by decide +kernel
example : result (.has i8 (.wrap "[]" i8) false) [[7],[8,7]] = some [[1]] := by decide +kernel
example : result (.interval i8 true false) [[4],[4],[4]] = some [[1]] := by decide +kernel
example : result (.interval i8 false false) [[4],[4],[4]] = some [[0]] := by decide +kernel
example : result (.interval i8 true true) [[4],[9],[0]] = some [[1]] := by decide +kernel
example : result (.extreme (.wrap "[]" i8) i8 true true) [[]] = some [[0],[0]] := by decide +kernel
example : result (.extreme (.wrap "[]" i8) i8 false true) [[2,-7,4]] = some [[-7],[1]] := by decide +kernel
example : result (.extreme (.wrap "[2]" i8) i8 true false) [[2,4]] = some [[4]] := by decide +kernel

-- A state-sensitive primitive. All calls append an event, even when
-- they leave or diverge. The trace is part of the checked observation.
structure Action where
  event : Nat
  reply : Pack
  exit : Nat := 0
abbrev Log := List Nat
def trace : Engine Log Action where
  signatureOf i := ⟨[],i.reply.map Value.ty⟩
  run i _ log :=
    let u := log ++ [i.event]
    match i.exit with
    | 0 => .ok u i.reply
    | 1 => .diverge u
    | k => .leave k u
def handler : Signal Log := fun k v w => (k,w ++ v.cells.map Int.toNat)
def tick (i : Nat) (vs : Pack) (k := 0) : Source Action :=
  .apply ⟨i,vs,k⟩ (.values [])
def run (s : Source Action) := execute trace handler (lower id s) []
def ok := Test.mk boolean false none
def good := tick 1 [n 3,n 4,bit true]
def bad := tick 1 [n 3,n 4,bit false]
def alt := Source.pair (tick 2 [n 7]) (tick 3 [n 8])
def guardF := tick 4 (flag false)
def guardT := tick 5 (flag true)
def hang := tick 6 (flag true) 1
def stop := tick 7 (flag false) 9

example : run (.recover ok good alt) = .ok [1] [n 3,n 4] := by decide +kernel
example : run (.recover ok bad alt) = .ok [1,2,3] [n 7,n 8] := by decide +kernel
example : run (.recover ok bad (.pair stop hang)) = .leave 9 [1,7] := by decide +kernel
example : run (.recover ⟨u8,true,some 8⟩ (tick 1 [n 2,n 27 u8]) hang) =
    .leave 8 [1,27] := by decide +kernel
example : run (.recover ⟨u8,true,some 8⟩ (tick 1 [n 2,n 0 u8]) stop) =
    .ok [1] [n 2] := by decide +kernel
example : run (.pair (.recover ok hang alt) stop) = .diverge [6] := by decide +kernel
example : run (.choose (.short true guardT hang) alt stop) =
    .ok [5,2,3] [n 7,n 8] := by decide +kernel
example : run (.short false guardF stop) = .ok [4] (flag false) := by decide +kernel
example : run (.short false guardT stop) = .leave 9 [5,7] := by decide +kernel
example : run (.short true guardF hang) = .diverge [4,6] := by decide +kernel
example : run (.choose stop hang good) = .leave 9 [7] := by decide +kernel
example : run (.pair hang stop) = .diverge [6] := by decide +kernel
example : run (.pair stop hang) = .leave 9 [7] := by decide +kernel

def mutant (s : Source Action) (t : Target Action) :=
  inspect trace.signatureOf t == ThorExpressionLink.shape trace.signatureOf s &&
    execute trace handler t [] != evaluate trace handler s []

-- Incorrect but type-correct. The event edges and result order matter.
example : mutant alt (lower id (.pair (tick 3 [n 8]) (tick 2 [n 7]))) := by decide +kernel
example : mutant alt (lower id (.pair (tick 2 [n 7]) (tick 2 [n 7]))) := by decide +kernel
example : mutant (.short true guardT hang) (lower id (.short false guardT hang)) := by decide +kernel
example : mutant (.choose guardF stop guardT) (lower id (.choose guardF guardT stop)) := by decide +kernel
example : mutant (.recover ok good alt) (lower id (.recover {ok with zeroIsSuccess := true} good alt)) := by decide +kernel
example : mutant (.recover ok good alt) (lower id alt) := by decide +kernel
example : mutant (.recover ok bad alt) (lower id alt) := by decide +kernel
example : mutant (.pair guardF guardT) (.gather (lower id guardT) (lower id guardF)) := by decide +kernel
example : mutant guardT (.branch (lower id guardT) (lower id guardT) (lower id guardT)) := by decide +kernel
example : inspect trace.signatureOf (lower id (.short true good stop)) = none := by decide +kernel
example : inspect trace.signatureOf (lower id (.recover ok good guardT)) = none := by decide +kernel
example : inspect trace.signatureOf (lower id (.choose guardF guardT alt)) = none := by decide +kernel
example : ThorExpressionLink.shape trace.signatureOf (.recover ok alt good) = none := by decide +kernel

end ExprTests

namespace ExprDecls
open ThorLocalTyping ThorLocalNative LocalNativeTests
open ThorCompositionPilot (World)
open ThorExpressionLocal (extra check)
open CompositionTests (api cfg normal initial)
open ThorComposition (mode schedule)
open ThorExpressionSlots (runtime)

-- The optional call's payload and success flag are separate results.
-- Other operations cannot silently supply a default value.
def abi : ThorExpressionLink.ABI where
  call p vs w :=
    if p.sig.results == [ThorCompositionPilot.word,boolean] then
      let x := (vs.flatMap Value.cells).headD 0
      .ok w [⟨ThorCompositionPilot.word,[x]⟩,bit (x == 7)]
    else .leave 99 w
  correct := by
    intro p vs w _ u xs eq
    split at eq
    · rename_i h
      cases eq
      exact (beq_iff_eq.mp h).symm
    · contradiction

def setup (items procSite : Site) : ThorExpressionLink.Context :=
  let key := ThorCompositionPilot.key
  let slots := api.params.map fun slot => {slot with key := key items}
  let h := {api with params := slots, imports := [key procSite]}
  let input := {normal with args := normal.args.map fun arg => (key items,arg.2),
                            oracle := fun _ n _ => .returns (n+1)}
  ⟨cfg,h,input,ExprTests.lib,abi,fun k _ w => (k,w)⟩

def world (b : Bool) := runtime b cfg.word (fun t => ⟨t,[0]⟩)
  (fun _ : World => 0) (fun _ _ => none)

def project : ThorLocalEmission.Effect World Value Nat → Option (List (String × Int) × List ThorTyped.Event)
  | .bind w xs [] => do
    let vs ← xs.mapM fun (slot,v) => do
      guard (v.ty == slot.2)
      let [x] := v.cells | none
      return (slot.1.1,x)
    return (vs,w.state.events)
  | _ => none

def replayExpr (src : ThorInput.Bytes) (start : Nat) (ctx : ThorLocalNative.Context) (bs : Bindings)
    (_fs : Factories) (_suffix : String) (observed : Evidence)
    (wanted : List (String × Int)) : Bool := (do
  let c := setup (← bs[1]?).2.1 (← bs[0]?).2.1
  guard (c.api.ok cfg && ThorTyped.accepts cfg c.api c.input)
  let skip := ((← ThorLocalEmission.tokensAt src 0).takeWhile (·.pos < start)).length
  let s := scope bs
  let summaries : ThorLocalAccess.Summaries := fun e => do
    let fact ← infer (extra src) s e
    let ts ← results false fact.meaning
    return ts.map (fun _ => .fresh)
  let p ← ThorLocalNative.lower (extra src) accepts (fun _ _ => none) s (store bs) summaries src skip ctx
  guard (p.packet = observed.packet ∧ p.resolver = observed.resolver)
  let args := (parts p.item.tree).initializers
  guard (args.all (ThorExpressionLocal.check c src s (mode p.item p.obs)))
  let g := ThorExpressionLocal.family c src s (ThorTyped.lower cfg)
  let cs ← schedule g p.item p.obs
  let .ok _ vs := ThorLocalEmission.evaluate g.source args initial | none
  let _ ← ThorExpressionSlots.checked false cfg.word p.obs.slots vs
  let targetResult ← project (← ThorComposition.run (world true) p.output p.obs g cs initial [])
  let srcResult ← project (← ThorLocalEmission.sourceRun (world false) (parts p.item.tree) p.obs.slots []
    g.source initial [])
  return targetResult == srcResult && targetResult.1 == wanted
  : Option Bool).getD false

def conversion (text : String) : Bool := (do
  let src := bytes text
  let s := scope []
  let p ← ThorLocalNative.lower (extra src) accepts (fun _ _ => none) s [] (summaries src s)
    src 0 ⟨0,none,"stem"⟩
  let c := setup (unit,4) (unit,9)
  let args := (parts p.item.tree).initializers
  guard (args.all (ThorExpressionLocal.check c src s (mode p.item p.obs)))
  let g := ThorExpressionLocal.family c src s (ThorTyped.lower cfg)
  let .ok _ vs := ThorLocalEmission.evaluate g.source args initial | none
  let ys ← ThorExpressionSlots.checked true cfg.word p.obs.slots vs
  return ys.map Value.ty == p.obs.slots.map Prod.snd
  : Option Bool).getD false

example : conversion "x: u8 = 255;" = true := by decide +kernel
example : conversion "x: u8 = 256;" = false := by decide +kernel
example : conversion "x: u8 = -1;" = false := by decide +kernel
example : conversion "x: i16 = -32768;" = true := by decide +kernel
example : conversion "x: i16 = -32769;" = false := by decide +kernel
example : conversion "x: u8 = 250+5;" = true := by decide +kernel
example : conversion "x: u8 = 250+6;" = false := by decide +kernel
example : conversion "x: u8 = 256-1;" = true := by decide +kernel
example : conversion "x: u8 = 2 ** 8;" = false := by decide +kernel
example : conversion "x: u8 = 2 ** 7;" = true := by decide +kernel
example : conversion "a,b: u8 = 0,256;" = false := by decide +kernel
example : conversion "a,b: u8 = 255,0;" = true := by decide +kernel

end ExprDecls

namespace ExtraChecks
open ExprTests
open ExprDecls (conversion)
example : conversion "x := \"abc\" * 2;" := by decide +kernel
example : conversion "x := 2 * \"ab\";" := by decide +kernel
example : conversion "x := \"a\" + \"b\";" := by decide +kernel
example : conversion "x := \"abc\" * -1;" = false := by decide +kernel
example : conversion "x := \"abc\" * (1 << 30);" = false := by decide +kernel
example : result (.cast intLiteral i8) [[128]] = none := by decide +kernel
example : result (.concat (.wrap "[1]" i8) (.wrap "[1]" u8) (.wrap "[2]" i8) 1)
    [[0],[1]] = none := by decide +kernel
example : result (.concat (.wrap "[1]" i8) (.wrap "[]" i8) (.wrap "[]" i8) 1)
    [[0],[1]] = none := by decide +kernel
end ExtraChecks

namespace MutationChecks
open ExprTests
example : result (.concat (.wrap "[2]" i8) (.wrap "[1]" i8) (.wrap "[3]" i8) 1)
    [[1],[2,3]] = none := by decide +kernel
example : result (.interval i8 false false) [[4],[],[3,7]] = none := by decide +kernel

-- Keep exactly the requested results on success. Drop the corresponding
-- default as well. A status must never be mistaken for the last payload.
def keep (s : Source (Sum Op Action)) :=
  Source.apply (.inl (.selectResults [i8,i8,boolean] [false,true,true])) s
def withSkip (success : Bool) : Source (Sum Op Action) :=
  .recover ok (keep (.apply (.inr ⟨1,[n 7,n 8,bit success],0⟩) (.values [])))
    (.apply (.inr ⟨2,[n 9],0⟩) (.values []))
def joined := extend (ThorExpressionOps.engine Log true .w64 lib) trace
example : inspect joined.signatureOf (lower id (withSkip true)) = some [i8] := by decide +kernel
example : execute joined handler (lower id (withSkip true)) [] = .ok [1] [n 8] := by decide +kernel
example : execute joined handler (lower id (withSkip false)) [] = .ok [1,2] [n 9] := by decide +kernel

def badMask : Source (Sum Op Action) :=
  .recover ok (.apply (.inl (.selectResults [i8,i8,boolean] [true,false,true]))
    (.values [n 7,n 8,bit true])) (.values [n 9])
example : execute joined handler (lower id badMask) [] ≠ .ok [] [n 8] := by decide +kernel
example : ThorExpressionSlots.prepare true .w64 false [(("value",3),i8)]
    (.ok 1 [n 128 intLiteral]) = none := by decide +kernel
example : ThorExpressionSlots.prepare true .w64 false [(("value",3),i8)]
    (.ok 1 [n (-128) intLiteral]) = some (.ok 1 [n (-128)]) := by decide +kernel
example : ThorExpressionSlots.prepare true .w64 true [(("value",3),i8)]
    (.ok 1 []) = some (.ok 1 []) := by decide +kernel
example : ThorExpressionSlots.prepare true .w64 false [(("value",3),i8)]
    (.leave 7 1) = some (.leave 7 1) := by decide +kernel
end MutationChecks
