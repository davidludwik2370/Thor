import P3GeneralSourceProtocol
import P3GeneralSourceGraphCases

namespace Production.Standard.General.Source.Raw.Tests
open Sequence.Fold Packages.Tests RequestTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def paths (s : Option Universe) :=
  s.map (fun u => u.files.flatMap (Replies.queries (Packages.context host input)))

#guard paths (composite "a") == some ["/p/calc","/p/calc/../leaf"]
#guard paths cycle == some []
#guard paths (exampleOf "import \"core:fmt\"\nmain :: proc() {}") == some []

def masked (ps : List String) :=
  (composite "a").bind (fun u => Replies.elaborate host input u.files (Replies.mask ps w))

#guard (masked ["/p/calc","/p/calc/../leaf"]).isSome
#guard (masked ["/p/calc/../leaf","/absent","/p/calc","/p/calc"]).isSome
#guard (masked ["/p/calc","/p/leaf"]).isNone
#guard (masked ["/p/calc/../leaf"]).isNone
#guard (Replies.mask ["/p/calc"] w (.listing "/p/calc")).isNone

def backEdge (target : String) := indexOf
  [⟨"/p","a.thor",ThorFrontResolve.spelling "package main\nimport c \"calc\"\nmain :: proc() {}\n"⟩,
   ⟨"/p/calc","b.thor",ThorFrontResolve.spelling ("package calc\n" ++ target ++ "\nx :: 1\n")⟩]
  (fun q => match q with
    | .binding "/p/calc/.." => some (.resolved "/p")
    | .binding "/p/calc/." => some (.resolved "/p/calc")
    | _ => w q)

def arrows (u : Option Universe) := do
  let s ← u
  let a := Question.answers (← Question.solve s)
  return Body.dependencies s.project a

#guard arrows (backEdge "import again \"..\"") == some [("/p","/p/calc"),("/p/calc","/p")]
#guard (linkSize (backEdge "import again \"..\"")).isNone
#guard arrows (backEdge "import me \".\"") == some [("/p","/p/calc"),("/p/calc","/p/calc")]
#guard (linkSize (backEdge "import me \".\"")).isNone
#guard linkSize (backEdge "") == some (1,0)
#guard linkSize cycle == some (3,4)

end Production.Standard.General.Source.Raw.Tests
