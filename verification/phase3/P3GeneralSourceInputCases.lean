import P3GeneralSourceCatalog
import P3PackageTests

namespace Production.Standard.General.Source.Raw.Tests
open Sequence.Fold Packages.Tests RequestTests
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

def indexOf (es : List ThorFrontDiscovery.Entry) (w : ThorShipReads.World := Packages.Tests.w) :
    Option Universe := do
  let img ← config host input
  let fs ← parse {img with disk := es} es
  return ⟨fs,← catalog w (Packages.context host input) fs,[],[]⟩

def lookup (s : Option Universe) (file name : String) (member : Option String := none)
    (a : Catalog.Answers := fun _ => none) :=
  (s.bind fun project => resolve project a ⟨(file,0,0),name,member,[]⟩).map (·.site)

def projectFiles : List ThorFrontDiscovery.Entry :=
  [⟨"/p","main.thor",spelling raw⟩,⟨"/p/calc","math.thor",spelling arithmetic⟩,
   ⟨"/p/leaf","base.thor",spelling leaf⟩]

def index := indexOf projectFiles

def gate (attr := "") :=
  indexOf [⟨"/p","a.thor",spelling "package main\nimport * \"calc\"\nmain :: proc() {}\n"⟩,
    ⟨"/p/calc","x.thor",spelling ("package calc\n" ++ attr ++ "value :: 1\n")⟩]

def conditional := indexOf [⟨"/p","a.thor",spelling
  "package main\nwhen true { x :: 2 } else { x :: 1 }\n"⟩]

-- dependencies
#guard lookup index "/p/main.thor" "answer" == some ("/p/calc/math.thor",37,43) &&
    lookup index "/p/main.thor" "calc" (some "twice") == some ("/p/calc/math.thor",90,95) &&
    lookup index "/p/main.thor" "twice" == some ("/p/calc/math.thor",90,95) &&
    lookup index "/p/main.thor" "bump" == some ("/p/leaf/base.thor",14,18) &&
    lookup index "/p/calc/math.thor" "other" (some "bump") == some ("/p/leaf/base.thor",14,18) &&
    lookup index "/p/main.thor" "other" (some "bump") == none &&
    lookup index "/p/main.thor" "calc" (some "other") == none

-- guarded
#guard lookup conditional "/p/a.thor" "x" none (fun _ => some true) == some ("/p/a.thor",25,26) &&
    lookup conditional "/p/a.thor" "x" none (fun _ => some false) == some ("/p/a.thor",41,42) &&
    conditional.map (fun u => ready u.project (fun _ => none)) == some false

-- privateImports
#guard lookup (gate "") "/p/a.thor" "value" == some ("/p/calc/x.thor",13,18) &&
    lookup (gate "@(private=\"file\") ") "/p/a.thor" "value" == none &&
    lookup (gate "@private ") "/p/a.thor" "value" == none &&
    lookup (gate "@private ") "/p/calc/x.thor" "value" == some ("/p/calc/x.thor",22,27) &&
    lookup (gate "@(private=\"file\") ") "/p/calc/x.thor" "value" =
      some ("/p/calc/x.thor",31,36)

def image : ThorFrontDiscovery.Image :=
  ⟨[],[],[("thor","/src/runtime")],"linux","amd64",false⟩

def walk (n : Nat) := Discovery.after Packages.Tests.w (follow host input image) input.root n
-- Use a finite prefix only in this example. The general reader uses
-- the exhausted import frontier, including duplicate paths to leaf.
#guard (walk 4).sources == projectFiles && (walk 4).pending.isEmpty
#guard (finish image (walk 2)).isNone
#guard (finish image (walk 4)).isSome
#guard (indexOf projectFiles (fun _ => none)).isNone

def variants (names : List (String × String)) :=
  indexOf (names.map fun (n,text) => ⟨"/p",n,spelling text⟩)

def hidden := [("a.thor","package main\na :: 1\n"),
               ("b.thor","#+private file\npackage main\na :: 2\n")]
#guard lookup (variants hidden) "/p/b.thor" "a" == some ("/p/b.thor",28,29)
#guard lookup (variants hidden) "/p/a.thor" "a" == some ("/p/a.thor",13,14)
#guard (variants (hidden ++ [("x.thor","package other\n")])).isNone
-- A missing prologue remains a missing parse. Once a package has been
-- found, an inactive file contributes neither names nor body errors.
#guard (variants (hidden ++ [("off.thor","#+ignore\ninvalid")])).isNone
#guard (variants (hidden ++ [("off.thor","#+ignore\npackage other\ninvalid")])).isSome
#guard (variants (hidden ++ [("on.thor","invalid")])).isNone
#guard (variants (hidden ++ [("z.thor","package main\na :: 3\n")])).map
    (fun u => ready u.project (fun _ => none)) == some false
#guard lookup (variants [("x.thor","package main\nx, y :: 1, 2\n")]) "/p/x.thor" "y" ==
    some ("/p/x.thor",16,17)

end Production.Standard.General.Source.Raw.Tests
