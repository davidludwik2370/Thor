import ThorOccurrenceReceipt
namespace OccurrenceTests
open ThorInput (word)
open ThorIndexFrontend
open ThorOccurrenceProject
open ThorOccurrenceRoles
open ThorOccurrenceChoice (Gate State select)
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

def row (k : String) (op : String := "") (p : Option Nat := none) : Row :=
  ⟨k,(0,1),p,"",op,0,⟨[],[]⟩⟩

-- Neither interval equality nor a match on spelling establishes identity.
def w := [row "File",row "Call" "" (some 0),row "Call" "" (some 1)]
def f : ThorFrontOverlay.Feature := ⟨"Run",(0,1),none⟩
example : (flags w [f,f,f]).map (·.2.1) = [some 1,some 2,none] ∧
    (events 4 w).map Prod.fst = [(4,0),(4,1),(4,2)] ∧
    ThorOccurrenceScope.childIds w 0 = [1] ∧
    ThorOccurrenceScope.childIds w 1 = [2] := by decide +kernel
example : roles "Binary" "-" ≠ roles "Unary" "-" ∧
    roles "Binary" "**" ≠ roles "Unary" "**" ∧
    roles "Unary" "^" ≠ roles "Deref" "" ∧
    roles "Assignment" "**=" ≠ roles "Binary" "**" := by decide +kernel

def earlier : ThorOccurrenceChoice.Trace := [((1,2),.arm (.config "key" false) true)]
def delayed : ThorOccurrenceChoice.Trace := [((2,4),.later),((4,7),.malformed)]
example : select [] (earlier ++ delayed) = .disabled 1 ∧
    select [("key",false),("key",true)] (earlier ++ delayed) = .pending 2 ∧
    select [] delayed.reverse = .invalid 4 ∧
    select [] [((1,2),.arm .pending true)] = .pending 1 ∧
    select [] [((1,2),.arm .pending false)] = .pending 1 := by decide +kernel

def readAt (name text : String) (i : Nat := 0) (cfg : ThorFrontFiles.Flags := []) :=
  read i cfg {source := ⟨"pkg",name,word text⟩,active := true}
def file (text : String) (check : File → Bool) (name := "x.thor") : Bool :=
  match readAt name text with
  | .parsed a => check a
  | _ => false

def broken := "package main\nmain :: proc( { }\n"
def simple := "package main\nx :: 1\n"
def mixed : ThorFrontCatalog.Catalog :=
  ⟨[{source := ⟨"a","x.thor",word simple⟩,active := true},
    {source := ⟨"a","other.thor",word broken⟩,active := false},
    {source := ⟨"b","x.thor",word simple⟩,active := true},
    {source := ⟨"b","bad.thor",word broken⟩,active := true}],[],[]⟩

#guard match project mixed with
  | [(0,x,.parsed a),(1,_,.inactive),(2,y,.parsed b),(3,_,.unavailable)] =>
    x.dir != y.dir && a.nodes.map Node.row == b.nodes.map Node.row &&
    a.nodes.map Node.site != b.nodes.map Node.site
  | _ => false

#guard file "package main /*odin-bounds*/\nx :: 1\n" (·.dialect == "migrated-odin")
#guard file "package main\n/*odin-bounds*/\nx :: 1\n" (·.dialect == "thor")
#guard file "package main /*odin-bounds*/\nx :: 1\n" (·.dialect == "native-odin") "x.odin"
#guard file "package main\nA :: enum int { A, B=5, C }\n" fun a =>
  a.decls.map (·.site.2) == [1,5,6,9] && a.live == a.nodes
#guard file "package main\n// on two\n// lines\nf :: fn(x: int) -> int { x**2 }\n" fun a =>
  a.routed && a.nodes[2]?.any (·.trivia) && a.pending.isEmpty &&
  (a.nodes[15]?.any fun n => n.row.op == "**" && n.owners == [4,1]) &&
  a.nodes[14]?.any fun n => n.overlays == [.syntaxForm .overlay "ImplicitReturn"]
#guard file "package main\nmain :: proc(){ o->dispatch(2) }\n" fun a =>
  a.routed && (a.nodes.filter (·.method)).map (·.site.2) == [8]
#guard readAt "x.thor" "package main\nmain :: proc(){ a + b }\n" == .unavailable
#guard file "package main\nmain :: proc(){ x := #run fib(5); y := f\"{x}\" }\n" fun a =>
  a.routed && (a.nodes.filter (!·.overlays.isEmpty)).map (·.row.kind) == ["Run","Interpolation"]
#guard file "package main\nmain :: proc(){ x :> 2; y := x when true else 3 }\n" fun a =>
  a.routed && a.edits.map Prod.snd == [.contextual "edit/immutable" "="] &&
  (a.nodes.filter (·.state != .enabled)).map (·.site.2) == [15]
#guard file "package main\nwhen false { when N { x :: 1 } } else { x :: 2 }\n" fun a =>
  a.pending.isEmpty && a.decls.map Node.state == [.disabled 1,.enabled]
#guard file "package main\nwhen N { x :: 1 } else { x :: 2 }\n" fun a =>
  a.decls.map Node.state == [.pending 1,.pending 1] && a.nodes[2]?.any (·.state == .enabled)
#guard !(ThorCompositeSelection.checked (ThorGrammarClosure.syntaxUse (row "Other")))
#guard !(ThorCompositeSelection.checked (.contextual (infixRole "+++") "+++"))
#guard !(documented (word "q") (row "Other") [])
#guard !(documented (word "/") (row "Other") [])
#guard !(documented (word "// ok") {row "Other" with span := (0,5)} [1])
#guard !(methodWrapper w (row "Other") [1,2])

-- Structurally malformed guard roles must never default to the else arm.
#guard file "package main\nget :: proc(x: Box) { switch v in x { case int: return } }\n" fun a =>
  a.routed && a.nodes.any fun n => n.row.op == "in" &&
    n.uses.contains (.contextual "syntax/switch" "TypeSwitch") &&
    !(n.uses.contains (.contextual "operator/membership" "in"))

def bad : Wire :=
  [{row "When" with wire := ⟨[("body",(0,1)),("else",(0,1))],[]⟩},
    row "Block" "" (some 0)]
example : ThorOccurrenceChoice.edgeGate [49] bad (0,1) = .malformed ∧
    ThorOccurrenceChoice.edgeGate [49] bad (1,1) = .malformed := by decide +kernel
end OccurrenceTests
