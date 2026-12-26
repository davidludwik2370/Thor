import ThorPrintBoundary

namespace PrintRegression
open ThorPrintSyntax
open ThorPrintNames
open ThorPrintOrigins (Fragment)
open ThorPrintBoundary (matchesRows)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Check both endpoints independently, including the empty cut inside a
-- deletion and coincident insertions preceding a replacement.
example : ThorPrintCuts.interval [(1,7,1)] 2 6 = (1,2) := by decide +kernel
example : ThorPrintCuts.interval [(1,7,0)] 2 2 = (1,1) := by decide +kernel
example : ThorPrintCuts.interval [(2,2,1),(2,2,2),(2,6,1),(6,6,1)] 2 2 = (5,5) := by decide +kernel
example : ThorPrintCuts.interval [(2,2,1),(2,2,2),(2,6,1),(6,6,1)] 2 6 = (5,6) := by decide +kernel

example : fresh [97,120,95,120,95] [97] 6 = [97,120,95,120,95,120,95] := by decide +kernel
example : ThorPrintSplice.applyEdits [1,2,3,4,5] 0 [(0,1,[8]),(1,1,[9]),(4,4,[6]),(4,5,[])] =
    [8,9,2,3,4,6] := by decide +kernel
example : ThorPrintCuts.interval [(0,1,1),(1,1,1),(4,4,1),(4,5,0)] 1 4 = (2,5) := by decide +kernel

def img : ThorPrintOrigins.Image := fun f => if f == "a" then [10,20,30,40] else [50]
def frag : Fragment := .wrap "debug" ("u",2,5,false)
    (.concat (.copy "a" 1 1) (.concat (.copy "a" 2 1) (.generated "b" 0 1 [70,80])))
def seg : List ThorPrintOrigins.Segment := [([20,30],"a",1,3,true),([70,80],"b",0,1,false)]
def ann : List ThorPrintOrigins.Mark := [(0,4,"debug","u",2,5,false)]
example : matchesRows img frag [20,30,70,80] seg ann = true := by decide +kernel
example : matchesRows img frag [20,99,70,80] seg ann = false := by decide +kernel
example : matchesRows img frag [20,30,70,80] [([20,30],"a",0,2,true),([70,80],"b",0,1,false)] ann =
    false := by decide +kernel
example : matchesRows img frag [20,30,70,80] seg [(0,3,"debug","u",2,5,false)] = false := by decide +kernel
example : matchesRows img frag [20,30,70,80] seg [] = false := by decide +kernel
example : matchesRows img frag [20,30,70,80] [([20,30],"a",1,3,true),([70,80],"b",0,1,true)] ann =
    false := by decide +kernel

def program : Form :=
  .invoke (.atom "pick") (.index (.atom "a")
    (.binary "*" 7 (.binary "+" 6 (.atom "i") (.atom "1")) (.atom "3")))

def block (s : String) :=
  ThorPrintExecution.parse (bytes s) == some (["a","b"],tree program)

def testBlock :=
  let good := "defer delete(a)\ndefer delete(b)\nreturn pick(a[(i+1) * 3])"
  block good && block ("/*λ*/ " ++ good ++ "; // tail") &&
  !(["defer delete(b); defer delete(a); return pick(a[(i+1)*3])",
     "defer delete(a); return pick(a[(i+1)*3])",
     "defer delete(a); defer delete(a); return pick(a[(i+1)*3])",
     good.replace "pick" "other", good.replace "(i+1)" "i+1",
     good.replace "a[" "b[",good.replace "i+1" "i-1",good ++ "\nreturn x",
     good.replace "3]" "3)",good.replace "3]" "3,]",good ++ " + 0"].any block)

def testDeclarations :=
  let value : Expr := .binary "/" (.atom "32") (.binary "/" (.atom "8") (.atom "2"))
  let wanted : Option Decl := some ("total",some "int",value)
  let eq := fun s => declaration (bytes s) == wanted
  eq "total: int = 32/(8/2)" && eq "total : int = 32 /*ü*/ / (8 / 2);\n" &&
  !["total := 32/(8/2)", "total: i32 = 32/(8/2)", "other: int = 32/(8/2)",
    "total: int = 32/8/2", "total: int = (32/8)/2"].any eq &&
  ["x := 2 ** 2","x := 2 ++ 2","x : = 2", "x := f(1,,2)", "x := f(,1)",
    "x := (x,y)", "x := 1 2", "x := 1; y := 2", "x := x[]", "x := y[1",
    "x := 1 +", "x := Y(/*", "x := \"\\q\"", "x := \"unterminated",
    "x := a + ()", "x := a)\n", "x := ()", "x := a + * b"].all
      (fun s => (declaration (bytes s)).isNone) &&
  declaration (bytes "λ := \"α\\\"\\n\"") == some ("λ",none,.atom "\"α\\\"\\n\"") &&
  declaration (bytes "λ := \"α\\n\"") != declaration (bytes "λ := \"α\\\"\\n\"") &&
  (declaration (bytes "a := 2 //" ++ [255])).isNone &&
  declaration (bytes "a := f(1, g())[2]") == some ("a",none,
    .index (.arg (.arg (.call (.atom "f")) (.atom "1")) (.call (.atom "g"))) (.atom "2"))

-- A separate table, including equal levels, all adjacent pairs and
-- protected left and right subexpressions. '=' is never a binary operator.
def levels := [("||",3),("&&",4),("==",5),("!=",5),("<",5),(">",5),("<=",5),(">=",5),
  ("+",6),("-",6),("|",6),("~",6),("*",7),("/",7),("%",7),("%%",7),("&",7),("&~",7),("<<",7),(">>",7)]

def combinations : IO Unit := do
  for (l,p) in levels do
    for (r,q) in levels do
      let a := Expr.atom "a"
      let b := Expr.atom "b"
      let c := Expr.atom "c"
      let left := Expr.binary r (.binary l a b) c
      let right := Expr.binary l a (.binary r b c)
      for (s,want) in [("a "++l++" b "++r++" c",if p < q then right else left),
                      ("(a "++l++" b) "++r++" c",left),
                      ("a "++l++" (b "++r++" c)",right)] do
        if declaration (bytes ("v := "++s)) != some ("v",none,want) then
          throw (IO.userError s)

def cfg : ThorFrontDiscovery.Image := ⟨[],[],[],"darwin","arm64",false⟩
def files (a b : String) : List ThorPrintBoundary.Output :=
  [("input","a.odin",.generated "a" 0 0 (bytes ("package main\n" ++ a ++ "\n"))),
   ("input","b.odin",.generated "b" 0 0 (bytes ("package main\n" ++ b ++ "\n")))]
def readProject (a b : String) :=
  observe (ThorPrintBoundary.project cfg img (files a b)) "input" [] 80 32 12
def multi := "Point :: struct { x: i32, y: int }\ninc :: proc(x:int)->int{return x+1}"
def client := "@(private=\"file\") helper :: proc(x:int)->int{return inc(x)}\nmain :: proc(){_ = helper(3)}"

def multiFile : IO Unit := do
  let some v := readProject multi client | throw (IO.userError "reparse")
  let users : List Symbol := [("input",none,"Point"),("input",none,"inc"),("input",none,"main")]
  let helper : Symbol := ("input",some 1,"helper")
  if !ThorPrintBoundary.accept cfg img (files multi client) "input" [] 80 32 12 users [helper] v then
    throw (IO.userError "private helper")
  if v.offsets.map (fun x => x.2.2.map (·.byte)) != [[0,8]] || v.results.length != 3 ||
      !v.links.any (fun (site,answer) => site.1 == 1 && answer.any (fun d => d.1 == 0)) then
    throw (IO.userError "missing layout or cross-file resolution")
  if linkedNames users [] v || linkedNames users [helper,helper] v ||
     linkedNames users [("input",none,"helper")] v ||
     linkedNames users [("input",some 0,"helper")] v ||
     linkedNames (users ++ [helper]) [helper] {v with names := helper::v.names} then
    throw (IO.userError "alias")
  if !distinct [helper,("input",some 0,"helper")] || distinct [helper,("input",none,"helper")] then
    throw (IO.userError "privacy")
  for (a,b) in [(multi.replace "i32" "int",client),(multi.replace "x:" "renamed:",client),
        (multi.replace "x+1" "x+2",client),(multi,client.replace "inc(x)" "helper(x)"),
        (multi,client.replace "@(private=\"file\") " ""),(client,multi),
        (multi,client.replace "helper" "alt"),(multi.replace "y: int" "y: i32",client)] do
    if readProject a b == some v then throw (IO.userError "changed link view")
  if observe {ThorPrintBoundary.project cfg img (files multi client) with arch := "unknown"}
      "input" [] 80 32 12 != none then throw (IO.userError "target")
  if observe {cfg with disk := [⟨"input","a.thor",bytes "package main\nmain :: proc() {}\n"⟩]}
      "input" [] 80 32 12 != none then throw (IO.userError "source passed as output")

end PrintRegression

#eval show IO Unit from do
  if !PrintRegression.testBlock then throw (IO.userError "defer or grouped call")
  if !PrintRegression.testDeclarations then throw (IO.userError "declarations")
  PrintRegression.combinations
  PrintRegression.multiFile
  IO.println "checked"
