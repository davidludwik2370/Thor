import P3GeneralInlinePath

namespace Production.Standard.General.History.SourcePlace.Inline.Tests
open PartC Lifetime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

-- Read the declarations, activation sites and returned expression out
-- of the same file used by the command tests. Only the test adapter
-- assumes these particular signatures and the two native leaf types.
def source := include_str "fixtures/inline-field-address/main.thor"

def leaf : Nodes → Option Form
  | [t] => if t.text == "int" then some (.leaf Calls.wordInt 8)
    else if t.text == "bool" then some (.leaf Calls.boolean 1) else none
  | _ => none

def record (resolve : Nodes → Option Form) (row : Nodes) : Option Form := do
  let [name,a,b,kw,body] := row | none
  guard ([a.text,b.text,kw.text,body.text] == [":",":","struct","{"])
  let groups ← Standard.Calls.groupParts (Standard.Choice.elements body.body)
  return .record (name.site,[]) name.text (← members resolve groups)

structure Input where
  shape : Form
  owner : Standard.Calls.Node
  formalArg : Standard.Calls.Node
  result : Standard.Calls.Node
  expr : Nodes

def parse (src : String) : Option Input := do
  let ts ← Standard.Calls.tokens "main.thor" (ThorFrontResolve.spelling src)
  let [_,_,pair,box,last,main] := Standard.Choice.statements ts | none
  let t ← record leaf pair
  let shape ← record (fun xs => do
    if let [dim,name] := xs then
      guard (name.text == t.format.repr.name)
      return .fixed (← Reference.Surface.extent dim) t
    leaf xs) box
  let [fnName,_,_,_,args,_,_,_,fnBody] := last | none
  let [p,_,_,ty] := args.body | none
  let [ret::addr::arg::tail] := Standard.Choice.statements fnBody.body | none
  guard (ret.text == "return" && addr.text == "&" && arg.text == p.text)
  let entry ← main.getLast?
  let [b,_,_,decl,_]::[q,_,_,call,params]::_ := Standard.Choice.statements entry.body | none
  let [amp,actual] := params.body | none
  guard (ty.text == shape.format.repr.name && decl.text == ty.text &&
    call.text == fnName.text && amp.text == "&" && actual.text == b.text)
  return ⟨shape,b,p,q,arg::tail⟩

def signed (bracket : Standard.Calls.Node) : Option Int :=
  match bracket.body with
  | [minus,n] => if minus.text == "-" then n.text.toNat?.map (fun i => -(i : Int)) else none
  | [n] => n.text.toInt?
  | _ => none

def start (s : Input) (locked : Bool) : Option (Heap × Location) := do
  let t := s.shape.format.repr
  let (w,h) := claim ⟨Literal.initial,1⟩ 31 9 ⟨t.name,List.replicate t.width 0,[]⟩
  if size : w.size = t.width then
    let v ← acquire (t := s.shape.format.repr) h (s.owner.site,[]) false 0 ⟨w,size⟩
      (fun _ => if locked then some s.owner.site else none)
    return (h,⟨s.shape,v⟩)
  else none

def capture (s : Input) (owner : Location) (mode : Dialect.Source) : Option Location := do
  let key := General.slot (s.formalArg.site,[]) false 1
  let p ← owner.address key
  locate mode false true (fun node k => (signed node).bind k) (fun _ => none)
    [[(s.formalArg.text,key)]] [(key,p)] s.expr
    (fun _ selected _ => selected.address (General.slot (s.result.site,[]) false 0))

def inspectResult (s : Input) : Option (List Nat × List Bool) := do
  let (h,root) ← start s false
  let (_,locked) ← start s true
  let q ← capture s root .thor
  let a := q.origin
  let w := a.allocation
  let h' ← writeWindow 8 h root.origin.allocation 0
    ⟨"Box",List.replicate 64 0 ++ (Pilot.encode 8).bits,[]⟩
  let (raw,off) ← readable h' w 0 8
  let r := Pilot.decode (bytesAt 8 raw off 8 "int")
  let after ← writeWindow 8 h' w 0 (Pilot.encode 42)
  let (raw2,_) ← readable after root.origin.allocation 0 72
  let changed := Pilot.decode (bytesAt 8 raw2 64 8 "int")
  let site := s.expr.head?.map (·.site)
  let now := fun state => Recorded.identified ⟨site,state,some (.read w 0 8),state,[a]⟩
  return ([s.shape.format.repr.width,w.base.offset,w.size,r.toNat,changed.toNat],
    [a.lineage == [General.slot (s.formalArg.site,[]) false 1,root.origin.localSlot],
    w.owner.isSome,now after,now (retire after root.origin.allocation.base),
    now (Flow.reissue after root.origin.allocation.base 9),
    (capture s locked .thor).isSome,(capture s root .migrated).isSome])

def examine (src : String) := (parse src).bind inspectResult

-- Run the entire source adapter, including the altered declarations.
#guard examine source == some ([72,64,8,8,42],[true,false,true,false,false,false,false])
#guard examine (source.replace "p.right" "p.left") ==
  some ([72,32,8,0,8],[true,false,true,false,false,false,false])
#guard (examine (source.replace "p.right" "p.unknown")).isNone
#guard (examine (source.replace "[-1]" "[-3]")).isNone
#guard (examine (source.replace "left, right:" "right, right:")).isNone

theorem readWidth : (parse source).map (fun x => x.shape.format.repr.width) = some 72 := by
  decide +kernel

-- Kernel checks of address and heap behavior start at resolved input.
-- Keep sites fixed when varying a selector. Replaying the full parser at
-- each use of each node would dominate kernel reduction.
def pos (n m : Nat) : Site := ("main.thor",n,m)
def shape : Form :=
  let pair := Form.record (pos 32 36,[]) "Pair"
    [("x",pos 49 50,.leaf Calls.wordInt 8), ("y",pos 52 53,.leaf Calls.wordInt 8)]
  .record (pos 61 64,[]) "Box" [("flag",pos 77 81,.leaf Calls.boolean 1),
    ("left",pos 89 93,.fixed 2 pair),("right",pos 95 100,.fixed 2 pair)]
def sample (field index : String) : Input :=
  ⟨shape,.mk "box" (pos 195 198) [],.mk "p" (pos 126 127) [],.mk "q" (pos 212 213) [],
   [.mk "p" (pos 157 158) [],.mk "." (pos 158 159) [],.mk field (pos 159 164) [],
    .mk "[" (pos 164 168) [.mk "-" (pos 165 166) [],.mk index (pos 166 167) []],
    .mk "." (pos 168 169) [],.mk "y" (pos 169 170) []]⟩


theorem returned : inspectResult (sample "right" "1") =
    some ([72,64,8,8,42],[true,false,true,false,false,false,false]) := by cbv

theorem sibling : inspectResult (sample "left" "1") =
    some ([72,32,8,0,8],[true,false,true,false,false,false,false]) := by cbv

theorem invalid :
    inspectResult (sample "unknown" "1") = none ∧
    inspectResult (sample "right" "3") = none := by
  constructor <;> cbv

theorem examined {src : String} {out : List Nat × List Bool} :
    examine src = some out ↔ ∃ s, parse src = some s ∧ inspectResult s = some out :=
  Option.bind_eq_some_iff

end Production.Standard.General.History.SourcePlace.Inline.Tests

