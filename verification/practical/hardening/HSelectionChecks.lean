import HSelection
import HAliasChecks

namespace Practical.Hardening.SelectionChecks
open Practical.Hardening Practical.Hardening.Control Practical.Hardening.Specialize
open Practical.Hardening.Selection
set_option autoImplicit false

def int := Ty.atom 0
def narrow := Ty.atom 1
def both (a b : Ty) := Ty.pair (.wrap 0 a) (.wrap 0 b)
def two (a b : Pattern) := Pattern.pair (.wrap 0 a) (.wrap 0 b)
def fixed (i : Nat) (a : Ty) : Target := ⟨i,0,[],.fixed (both a a)⟩
def generic (i : Nat) : Target := ⟨i,1,[],two (.slot 0) (.slot 0)⟩
def distinctArgs : Target := ⟨1,2,[],two (.slot 0) (.slot 1)⟩
def closed (a : Ty) : Target := {generic 0 with captured := [(0,a)]}

theorem sharedParameter : resolve (generic 0) (both int int) = some (0,[int]) := by decide +kernel
theorem conflict : resolve (generic 0) (both int narrow) = none := by decide +kernel
theorem ordered : resolve distinctArgs (both narrow int) = some (1,[narrow,int]) := by decide +kernel
theorem binding : resolve (closed int) (both narrow narrow) = none := by decide +kernel
theorem missing : resolve {distinctArgs with arity := 3} (both int int) = none := by decide +kernel
theorem outside : resolve {distinctArgs with arity := 1} (both int int) = none := by decide +kernel
theorem tag : resolve (generic 0) (.pair (.wrap 1 int) (.wrap 0 int)) = none := by decide +kernel
theorem short : resolve distinctArgs (.wrap 0 int) = none := by decide +kernel
theorem captureOnly : resolve ⟨5,1,[(0,narrow)],.fixed int⟩ int = some (5,[narrow]) := by decide +kernel

def put (i : Nat) := Code.act (.create i)
def save := Code.act (.use (.copy 2 1))
def start := Code.jump .next
def branch (a b : Code) := Code.choose (.input 0 true) a b
def change := Code.seq (put 0) (branch (put 1) start)

def site (a b : Cell) (t : Ty) (p : Code) (slot : Nat := 1) : Site :=
  ⟨p,fun _ => .unknown,fun i => (1,if i = 0 then a else b),slot,both t t⟩

def sample (c : Cell) := site (.known (fixed 0 int)) c int change

def reader (i : Nat) : Route.Routine :=
  ⟨.seq (.act (.use (.inspect i))) (.jump (.ret [none])),[],[]⟩

def library (retired : Nat) (named : Bool) : Library :=
  let arg := fun i => if named then 1-i else i
  let actuals := if named then [1,0] else [0,1]
  ⟨⟨2,fun i => actuals[arg (i%2)]?.getD 0,fun i => i < 2 && i+1 != retired⟩,
   [false],fun k => some (reader k.1)⟩

def mixed := sample (.known (generic 1))
theorem droppedGeneric : check mixed (library 2 false) 32 = false := by decide +kernel
theorem droppedConcrete : check mixed (library 1 true) 32 = false := by decide +kernel
theorem bothLive : check mixed (library 0 true) 32 = true := by decide +kernel
theorem nilArm : collect (sample .nil) 32 = none := by decide +kernel
theorem opaqueArm : collect (sample .unknown) 32 = none := by decide +kernel
theorem oneMismatch : collect (sample (.known (closed narrow))) 32 = none := by decide +kernel
theorem limited : collect mixed 1 = none := by decide +kernel
theorem noBody : check mixed { library 0 false with body := (fun k =>
    if k = (1,[int]) then none else some (reader 0))} 32 = false := by decide +kernel
theorem trap : collect {(sample .nil) with body := branch (.jump .stop) (put 0)} 32 =
    some [(0,[])] := by decide +kernel
theorem prior : collect {mixed with body := .seq (put 0) (.seq save (put 1)),slot := 2} 32 =
    some [(0,[])] := by decide +kernel
theorem newest : collect {mixed with body := .seq (put 0) (put 1)} 32 = some [(1,[int])] :=
  by decide +kernel
theorem retiredSlot : collect {mixed with body := .seq change (.act (.use (.drop 1)))} 32 =
    none := by decide +kernel

-- The same declaration with two different captured substitutions, neither
-- constrained by the call arguments. Looking up just the body id loses one.
def specializeTwice := site
  (.known ⟨0,1,[(0,int)],.fixed (both int int)⟩)
  (.known ⟨0,1,[(0,narrow)],.fixed (both int int)⟩) int change
theorem distinctKeys : check specializeTwice { library 2 false with body :=
    (fun k => some (reader (if k.2 = [narrow] then 1 else 0)))} 32 = false := by decide +kernel

def path (n : Nat) : Code × Nat :=
  match n with
  | 0 => (change,1)
  | 1 => (.seq (put 1) (branch (put 0) start),1)
  | 2 | 6 => (.seq (put 0) (put 1),1)
  | 3 | 5 => (.seq (put 0) (.seq save (put 1)),2)
  | 4 => (change,1)
  | 7 => (.seq (put 1) (.seq save (put 0)),2)
  | 8 => (.seq change (.seq save (put 0)),2)
  | _ => (branch (put 0) (put 1),1)

def render (k : Key) : String :=
  toString k.1 ++ String.join (k.2.map fun t => if t = int then ":int" else ":i32")

def row (n : Nat) : String :=
  let a := if n / 6 % 2 = 0 then int else narrow
  let (x,y) := match n / 12 % 3 with
    | 0 => (fixed 0 a,generic 1)
    | 1 => (generic 0,fixed 1 a)
    | _ => (generic 0,distinctArgs)
  let (p,i) := path (n / 36)
  let q := site (.known x) (.known y) a p i
  let b := library (n%3) (n / 3 % 2 == 1)
  match collect q 32 with
  | none => "incomplete"
  | some ks =>
    let keys := (ks.map render).eraseDups.mergeSort
    String.intercalate "," keys ++ " " ++ toString (check q b 32)

end Practical.Hardening.SelectionChecks
