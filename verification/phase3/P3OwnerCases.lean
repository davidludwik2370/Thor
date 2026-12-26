import P3OwnerTests
import P3PackageCases

namespace Production.Standard.Packages.Owned
open PartC
open Calibration (trial refusal visit)
open Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

example : early = substitute raw "a ~:= relay(4)" "a ~:= relay(4); delete(a)" := by decide +kernel
example : trace.map Prod.snd =
    [(216,325),(235,243),(194,204),(115,129),(108,111),(134,144),(149,159),(194,204),(229,230),
     (245,254),(265,273),(194,204),(115,129),(108,111),(134,144),(149,159),(194,204),(259,260),
     (290,297),(63,68)] := by decide +kernel
example : path early 120 1 = none := by decide +kernel
example : path raw 120 190 = none := by decide +kernel

def ending (body : String) := substitute raw "return row" body
def zeros := [Blocks.newline 0, Blocks.newline 0]

example : trial (ending "alias := row; return alias") 120 190 = some out := by decide +kernel
example : trial (ending "alias := row; return alias") 120 1 = none := by decide +kernel
example : trial (ending "defer delete(row); return make([]int, 1)") 120 190 =
    some zeros := by decide +kernel
example : trial (ending "alias := row; delete(alias); return make([]int, 1)") 120 190 =
    some zeros := by decide +kernel
example : trial (ending "if x > 0 { return row }; delete(row); return make([]int, 1)") 120 190 =
    some out := by decide +kernel
example : trial (ending "if x > 6 { return row }; delete(row); return make([]int, 1)") 120 190 =
    some [Blocks.newline 0, Blocks.newline 8] := by decide +kernel
example : trial (substitute raw "a ~:=" "a~ :=") 120 190 = some out := by decide +kernel
example : trial (substitute raw "b ~:>" "b~ :>") 120 190 = some out := by decide +kernel
example : trial (substitute raw "a ~:= relay(4)" "a := relay(4); defer delete(a)") 120 190 =
    some out := by decide +kernel
example : trial (substitute raw "a ~:= relay(4)" "a := relay(4)") 120 190 =
    none := by decide +kernel
example : trial (substitute raw "a ~:= relay(4)" "a ~:= relay(4); delete(a)") 120 190 =
    none := by decide +kernel
example : trial (substitute raw "return row" "return row[:]") 120 190 =
    none := by decide +kernel

def fault (text : String) := (refusal text 120).map (fun c => (c.rule,c.location.2,c.related.map Prod.snd))
example : fault (ending "extra := make([]int, 1); return row") =
    some ("fn-named",(149,154),[]) := by decide +kernel
example : fault (ending "delete(row); return row") =
    some ("storage-clean",(162,172),[(149,160),(115,129)]) := by decide +kernel
example : fault (ending "defer delete(row); return row") =
    some ("storage-clean",(168,178),[(155,166),(115,129)]) := by decide +kernel
example : fault (ending "alias := row; delete(alias); return row") =
    some ("storage-clean",(178,188),[(163,176),(115,129)]) := by decide +kernel
example : fault (ending "return row[:]") =
    some ("fn-result",(96,101),[(156,162)]) := by decide +kernel

def change (body : String) := substitute active "hold := xs; return hold" body
example : refusal (change "return xs") 120 = some site := by decide +kernel
example : refusal (change "return xs[:]") 120 = some site := by decide +kernel
example : refusal (change "v := xs[:]; return v") 120 = some site := by decide +kernel
example : fault (change "xs[0] = 5; return make([]int, 1)") =
    some ("fn-input",(45,54),[]) := by decide +kernel
example : fault (change "delete(xs); return make([]int, 1)") =
    some ("fn-input",(45,55),[]) := by decide +kernel
example : trial (change "return make([]int, 1)") 120 30 = some [] := by decide +kernel

-- No successful classification on a stale read, duplicate cleanup,
-- unproved loop or invalid scoped view. A forbidden alias has a specific error.
example : (visit (ending "alias := row; delete(row); return alias[:]")).isNone := by decide +kernel
example : (visit (ending "defer delete(row); delete(row); return row")).isNone := by decide +kernel
example : (visit (ending "for x > 0 { delete(row) }; return row")).isNone := by decide +kernel
def replaceUse (s : String) := substitute raw "fmt.println(read(a))" s
example : (fault (replaceUse "v := b; v[0] = 3")).map Prod.fst = some "binding-slice" := by decide +kernel
example : (visit (replaceUse "v ~:= a[:]")).isNone := by decide +kernel
example : (visit (replaceUse "v ~:= a")).isNone := by decide +kernel
example : (fault (replaceUse "b[0] = 3")).map Prod.fst = some "binding-slice" := by decide +kernel

end Production.Standard.Packages.Owned
