import P3FinalStation
import P3Requests
import P3FinalFilesCases

-- Reduction checks only. There is no assumed compiler, judgment or
-- witness of the top-level claim in these controls.
namespace Production.Standard.Final.BindingCases
open External Provision.Process
open PartC (Tree)
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 8000

open General.Source Files.Controls
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
private def layoutOf (text : String) : Option General.Ground := do
  let fs ← Raw.parse img [one ("package main\nP :: " ++ text ++ "\n")]
  let s ← Raw.assemble RequestTests.host Packages.Tests.input fs (fun _ => some .missing)
  Values.declared s (fun _ => none) (("/p/main.thor",13,14),[])

#guard layoutOf "struct { a: int, b: bool }" ==
  some (.aggregate "struct" [("a",.native "int"),("b",.native "bool")])
#guard layoutOf "distinct int" == some (.native "int")
#guard layoutOf "enum { X, Y }" == none

private def nominal : PartC.Callee := (("/p/types.thor",30,31),[])
private def aliasKey : PartC.Callee := (("/p/types.thor",55,56),[])
private def recordShape : General.Ground := .aggregate "struct" [("a",.native "int")]
#guard Values.shapeAt (fun k => if k == nominal then some recordShape else none)
    (fun _ => some (.declared nominal)) aliasKey == some recordShape
#guard Values.shapeAt (fun _ => none) (fun _ => some (.declared nominal)) nominal == none
#guard Values.shapeAt (fun _ => none) (fun _ => none) nominal == none

private def early : Cause := ⟨"check","names-scope",("p",1,2),[]⟩
private def later : Cause := ⟨"check","call-site",("p",4,5),[early.location]⟩
private def entry : Cause := ⟨"check","fn-input",("p",7,8),[]⟩
private def rules (a : General.Source.Preflight) (b : Option (Cause × List Cause))
    (c : Option Cause) :=
  (Diagnostics.prior a b c).map (fun (first,rest) => (first::rest).map Cause.rule)

#guard rules (.invalid early [later]) (some (later,[])) (some entry) ==
  some ["names-scope","call-site"]
#guard rules .ready (some (later,[early])) (some entry) == some ["call-site","names-scope"]
#guard rules .incomplete none (some entry) == some ["fn-input"]
#guard rules .incomplete none none == none
#guard rules .ready none none == none

private def key := "/p/a.odin"
private def disk : Tree := [(key,[65]),("/p/b.odin",[66]),("/p/m.txt",[77]),("/p/sub/q.odin",[81])]
private def one : Tree := [(key,[65])]
private def pkg : ThorShipCall.Call := ("odin",["check","/p"],[])
private def single : ThorShipCall.Call := ("odin",["build",key,"-file"],[])

#guard External.bytesAt disk key == some [65]
#guard External.bytesAt (one ++ disk) key == none
#guard External.bytesAt [(key,[256])] key == none
#guard (imageAt [(key,[])] key).isNone
#guard (snapshot ⟨[key,key],[],[]⟩ disk).isNone
#guard (snapshot ⟨[key,"absent"],[],[]⟩ disk).isNone
#guard snapshot ⟨["/p/b.odin",key],[],[]⟩ disk == some [("/p/b.odin",[66]),(key,[65])]
#guard (fileChange disk [(key,[67])] "/p" "a.odin").map
  (fun w => (w.prior,w.updated)) == some ([65],[67])
#guard (fileChange disk [] "/p" "a.odin").isNone
#guard (roots disk pkg).map (List.map Prod.fst) == some [key,"/p/b.odin"]
#guard !sameRoots disk one pkg
#guard sameRoots disk one single
#guard !sameRoots disk [(key,[83])] single
#guard !sameRoots disk disk ("odin",["build"],[])

-- Import reads can distinguish a changed helper even for identical
-- entry files. A negative lookup also belongs to the snapshot.
private def dep : ThorShipReads.Task Bool :=
  .ask (.file "/p" "sub/q.odin") fun
    | .data _ => .done true
    | .missing => .done false
    | _ => .fail
#guard checks disk disk dep
#guard checks one one dep
#guard !checks disk one dep
#guard !checks one disk dep
#guard !checks disk [("/p/sub/q.odin",[77])] dep

private def packageLine := spelling "one warning\n/p\n"
#guard (receipt packageLine disk).map (·.entry.names) == some [key,"/p/b.odin"]
#guard (receipt packageLine disk).any (·.exact one) == false
#guard (receipt (spelling (key ++ "\n")) disk).any (·.exact one)
#guard (receipt (spelling (key ++ "\nextra\n")) disk).isNone
#guard (receipt (spelling key) disk).isNone
#guard (receipt [255,10] disk).isNone
#guard (receipt (spelling "/gone\n") disk).isNone
private def page : Tree := [("/p/λ.odin",[9])]
#guard (receipt (spelling "/p/λ.odin\n") page).any (·.exact page)

private def request : SpawnArgs := ⟨key,"/p",["--arg"],[3],true,false⟩
#guard (handoff [] request).isNone
#guard (handoff disk request).any (fun child =>
  child.image.contents == [65] && child.argv == ["--arg"] && child.cwd == "/p" &&
  child.stdin == [3] && child.inheritStdout && !child.inheritStderr)

private def rejected (r : Option Driver.Return) : Transaction := ⟨.rejected,fun _ => r⟩
private def budget := limits RequestTests.host 7
#guard budget.number == 7 && budget.resource == 7
#guard ((rejected none).reply budget).isNone
#guard ((rejected (some ⟨.exit 1,[1],[2],false,false,none⟩)).reply budget).any
  (fun r => r.status == .exit 1 && r.stdout == [1] && r.stderr == [2])
#guard ((rejected (some {status := .exit 0})).reply budget).isNone
#guard ((rejected (some {status := .exit 1, output := some ⟨"old",⟨2,[]⟩⟩})).reply budget).isNone

-- Notification is delivered once, to the suspended state. Later
-- non-internal events cannot silently pass as a parent exit.
private def machine : External.Machine where
  State := Nat
  load _ := 0
  current
    | 0 => .internal
    | 1 => .exit 19
    | 3 => .cache ⟨[],"memo",(.parser,"slot"),fun _ => none⟩ (some [7])
    | 4 => .cache ⟨[],"memo",(.parser,"slot"),fun _ => none⟩ none
    | 5 => .issue
    | _ => .spawn request
  advance q
    | .wait (.exited _) => q
    | .wait _ => 2
    | .cache (some [7]) => 1
    | .cache none => 0
    | _ => q + 1
  files _ := []
  stdout _ := []
  child _ _ := False

private def after (q : Waiting Nat) (notice : Notification) : Option Int :=
  match (External.parent machine).step q notice with
  | .exit status => some status
  | .failed => none
  | .next (.running n) => some (-1-Int.ofNat n)
  | .next _ => none
#guard after (.suspended 0) (.exited 5) == some (-1)
#guard after (.running 0) (.exited 5) == some (-2)
#guard after (.running 1) (.exited 5) == some 19
#guard after (.running 2) (.exited 5) == none
#guard after (.running 3) (.exited 5) == some (-2)
#guard after (.running 4) (.exited 5) == some (-1)
#guard after (.running 5) (.exited 5) == none

end Production.Standard.Final.BindingCases
