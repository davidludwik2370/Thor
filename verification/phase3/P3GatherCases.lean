import P3GatherProofs
import P3OwnerTests

namespace Production.Standard.Packages.Constructed
open PartC Flow
open Calibration (visit trial)
set_option autoImplicit false
set_option maxRecDepth 95000
set_option maxHeartbeats 160000000

def lines (xs : List String) : List Effect :=
  xs.map fun x => .io "stdout" (ThorFrontResolve.spelling x ++ [10])

def raw := include_str "fixtures/gather/main.thor"
def keyed := include_str "fixtures/keyed/main.thor"
def flat := include_str "fixtures/flatten/main.thor"
def sequence := lines ["4","4","1","19","19","[8, 38]","[4, 2, 21]","-2","1","[4, 1, 0, 1]"]
def mapped := lines ["2","true","true","1","10","0","11","1","12","2","12","0","true","1"]
def flattened := lines ["[2, 3, 2, 3]","2","20","0"]

-- Run the same raw bytes, including all earlier source readers, the
-- initial heap, all helpers and every deferred release.
theorem live : trial raw 280 1300 = some sequence := by decide +kernel
theorem effects : trial keyed 280 1500 = some mapped := by decide +kernel
theorem unpack : trial flat 280 1600 = some flattened := by decide +kernel

def program (s : String) :=
  "package main\nimport \"core:fmt\"\nmain :: proc() { " ++ s ++ " }\n"
def site (p : Nat × Nat) : Site := ("/p/main.thor",p)
def fixed := program "s ~:> [i for i in 1..=4]; s[0] = 7; fmt.println(s)"
def issue : Cause := ⟨"check","binding-slice",site (74,78),[site (48,49)]⟩
theorem denied : ((visit fixed).map fun g => g.code.flatMap fun f => f.2.errors) = some [issue] :=
  by decide +kernel

def staleSet := program "s := set[int]{2, 1, 2}; a := s; delete(s); fmt.println(2 in a)"
def staleMap := program "t := map[int]int{i=i+7 for i in 1..=2}; a := t; delete(t); fmt.println(a[1])"
def staleSource := program "a := make([]int, 3); b := a; delete(a); c ~:= [x for x in b]; fmt.println(c)"
def firstSet := [(39,112),(53,70),(48,49),(72,73),(80,89),(103,109)].map site
theorem expiredSet : Owned.path staleSet 120 250 = some firstSet := by decide +kernel
theorem expiredSource : Owned.path staleSource 120 250 =
    some ([(39,126),(53,67),(48,49),(69,70),(77,86),(103,105),(97,100),
           (97,100),(97,105),(101,102)].map site) := by decide +kernel
theorem expiredMap : ((Owned.path staleMap 120 500).bind List.getLast?) =
    some (site (119,123)) := by decide +kernel

def literal := program "s ~:= [x+i for x,i in [7,0,7] if x>0]; fmt.println(s)"
example : trial literal 120 350 = some (lines ["[7, 9]"]) := by decide +kernel
example : trial (program "m ~:= map[int]int{x=x*2 for x in [-2,2]}; fmt.println(m[9]); fmt.println(9 in m)")
    120 350 = some (lines ["0","false"]) := by decide +kernel
example : trial (program "a ~:= [x for x in 9223372036854775806..=9223372036854775807]; fmt.println(len(a))")
    120 350 = some (lines ["2"]) := by decide +kernel
example : trial (program "for n:int in 0..<3 { a ~:= [i for i in 0..<n]; fmt.println(len(a)) }")
    120 500 = some (lines ["0","1","2"]) := by decide +kernel

-- Reject an inappropriate literal, unpack domain, multiple / nested
-- loops and filters. There must be no accidental success via another
-- grammar or by ignoring the second clause.
def outside := ["[i for i in 1..<3 for j in 1..<2]", "[i for i in 1..<3 if true if true]",
  "[len([j for j in 1..<3]) for i in 1..<2]", "[..i for i in 1..<3]",
  "map[int]int{i for i in 1..<3}", "set[int]{true for i in 1..<3}",
  "map[int]int{1=2}", "[dynamic]int{1,2}", "[i for i in 1..<3 if 1]"]
example : outside.all (fun x =>
    (visit (program ("a ~:= " ++ x ++ "; fmt.println(len(a))"))).isNone) := by decide +kernel

end Production.Standard.Packages.Constructed
