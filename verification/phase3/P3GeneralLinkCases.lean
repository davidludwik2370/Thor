import P3GeneralClosure
import P3GeneralDeterminism

/- fixtures/linked-recursion, at the resolved-tree boundary. Name
   selection is fixed here, while parameter binding, recursion, return
   and deferred observations follow from the general rules. -/
namespace Production.Standard.General.Resolved.Core.Tests
open PartC Control
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000

def site (pos : Nat) : Site := ("total.thor",pos,pos+1)
def entryKey : Callee := (("main.thor",32,36),[])
def totalKey : Callee := (site 32,[])
def argKey : Callee := (site 46,[])
def arg : Expr := .name argKey
def lit (x : BitVec 64) : Expr := .literal (.data (.number x))
def display (x : Expr) : Expr := .primitive (site 23) .println [x]
def op (f : Calls.Op) (x y : Expr) : Expr := .primitive (site 14) (.binary f) [x,y]
def invoke (e : Expr) : Expr := .direct (site 13) totalKey [e]
def total : Decl :=
  ⟨⟨totalKey,false,"odin",[⟨"n",argKey.1,⟨.base .int,.inferred,none,false⟩⟩],[⟨.base .int,none⟩]⟩,
   .conditional (op .eq arg (lit 0))
     (.ret (site 5) [lit 0])
     (.ensure (.ret (site 6) [op .add arg (invoke (op .sub arg (lit 1)))]) (display arg))⟩

def program (arg : Expr) : Decl :=
  ⟨⟨entryKey,false,"odin",[],[]⟩,.thenDo (display (invoke arg)) (display (invoke (lit 0)))⟩

def front := program (lit 4)
def files : Files := [[front],[total]]
def project := main files entryKey

def starts (p : Project Item) : Option (Flow.Config p.machine) :=
  Flow.enter p.machine (Flow.initial [] [])

def witness (ds : Files) (fuel : Nat) : Option Flow.Answer := do
  let p ← assembled ds entryKey
  Flow.finish fuel (← starts p)

def out : Flow.Answer :=
  ⟨[1,2,3,4,10,0].map Blocks.newline,.returned [],Literal.initial⟩

theorem complete : witness files 320 = some out := by decide +kernel

theorem reorder : (main [[total,front]] entryKey).machine = project.machine := by
  apply entryPermutation
  exact List.Perm.swap _ _ []

theorem closure :
    (assembled [[front]] entryKey).isNone ∧
    (assembled [[total],[front,total]] entryKey).isNone ∧
    (assembled [[total]] entryKey).isNone ∧
    (assembled files entryKey).isSome ∧
    (witness files 2).isNone := by decide +kernel

-- A different specialization cannot accidentally supply a missing body.
def other : Decl :=
  ⟨{total.head with key := (totalKey.1,[("T",⟨"typeid",[1],[]⟩)])},.ret (site 5) [lit 0]⟩
def dead : Decl :=
  ⟨other.head,.conditional (op .eq (lit 1) (lit 2))
    (.direct (site 0) (site 0,[]) []) other.body⟩

theorem identity :
    (assembled [[front,other]] entryKey).isNone ∧
    (assembled [[front,total,other]] entryKey).isSome ∧
    (assembled [[front,total,dead]] entryKey).isNone := by decide +kernel

theorem safe : Vetting.Safe (Flow.memory project.machine) := by
  apply closed (n := 320) (ans := out) (p := project)
    (q := config project (Authority.enter Literal.initial [])
      (.bind (.call entryKey entryKey.1 []) (fun vs =>
        if vs.isEmpty then skip else malformed "main returned values")) [] 0)
    (fun _ _ => rfl)
  · decide +kernel
  · decide +kernel

end Production.Standard.General.Resolved.Core.Tests
