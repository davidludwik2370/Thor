import P3RemapProofs
import P3PatchCases

namespace Production.Delivery.Child.Remap.Tests
open PartC PatchTests
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 40000000

def original (first last : Nat) : Site := ("main.thor",first,last)
def table (size base : Nat) :=
  Diagnostic.graph "out" size [⟨0,size,original base (base+size),true⟩]
def indexed (text : String) (base : Nat) : Bundle :=
  {fromText text 10 with origins :=
    (("other",0,2),("untouched.thor",2,7)) :: table (spelling text).length base}
def applyOne (text : String) (base : Nat) (l : Local) :=
  repair (indexed text base) [diagnostic l.start,diagnostic l.start]
    (fun file _ _ => if file == "out" then some l else none)
def query (b : Option Bundle) (i j : Nat) (file := "out") :=
  b.bind (fun r => r.origins.lookup (file,i,j))
-- exactGraph proves membership by a single query. Avoid repeatedly
-- constructing every O(n²) entry just to exercise one cut.
def ask (params : String × Nat × Local) (i j : Nat) :=
  let (text,base,l) := params
  let xs := pieces (spelling text) 0 (patches [l,l])
  get (table (spelling text).length base) "out" xs i (j-i)
def updated := (plain,30,localX)
def wrapped := (short,29,single)

def compact := applyOne "ab" 40 {localX with start := 0,stop := 1}

theorem clipped : ask updated 19 28 = some (original 49 51) := by decide +kernel
theorem insertion : ask updated 21 30 = some site := by decide +kernel
theorem suffix : ask updated 28 30 = some (original 51 53) := by decide +kernel
example : ask updated 10 11 = some site := by decide +kernel
example : ask updated 30 30 = some (original 53 53) := by decide +kernel
example : ask updated 31 31 = none := by decide +kernel
example : query compact 0 2 "other" = some ("untouched.thor",2,7) := by decide +kernel
example : query compact 0 2 "missing" = none := by decide +kernel

-- Deleting "do" shifts the space before the declaration. At the same
-- old offset the dummy is appended before the closing brace.
theorem space : ask wrapped 8 10 = some (original 39 40) := by decide +kernel
example : ask wrapped 9 11 = some site := by decide +kernel
example : ask wrapped 11 12 = some site := by decide +kernel
example : ask wrapped 12 16 = some (original 41 45) := by decide +kernel
example : ask wrapped 21 25 = some (original 50 51) := by decide +kernel
example : ask wrapped 22 24 = some site := by decide +kernel
example : ask wrapped 29 31 = some site := by decide +kernel
example : ask wrapped 31 31 = some site := by decide +kernel
example : (applyOne short 29 {single with wrap := some ⟨8,10,21⟩}).isSome = false := by decide +kernel
example : (applyOne short 29 {single with wrap := some ⟨8,9,22⟩}).isSome = false := by decide +kernel
example : (applyOne short 29 {single with wrap := some ⟨8,12,22⟩}).isSome = false := by decide +kernel

def insertAt (n : Nat) : Patch := ⟨"out",.opening n,site⟩
def lookup (direct : Bool) (i n : Nat) :=
  let old := Diagnostic.graph "out" 4 [⟨0,4,original 7 11,direct⟩]
  get old "out" (pieces (spelling "aλb") 0 [insertAt 3]) i n

theorem equalWidths :
    lookup true 1 4 = some (original 8 10) ∧
    lookup false 1 4 = some (original 7 11) := by decide +kernel
example : lookup false 3 0 = some site := by decide +kernel
example : lookup true 5 0 = some (original 10 11) := by decide +kernel
example : lookup false 5 0 = some (original 7 11) := by decide +kernel
example : lookup false 6 0 = some (original 7 11) := by decide +kernel
example : lookup true 6 0 = some (original 11 11) := by decide +kernel
example : rewrite (spelling "aλb") 0 [insertAt 2] = none := by decide +kernel

-- A second correction reads the map from the first. A name at the old
-- offset is no longer the same declaration.
def twice (i : Nat) :=
  let l := {localX with start := i, stop := i+1, original := original 41 42}
  compact.bind fun b => repair b [diagnostic i] (fun _ _ _ => some l)

theorem second : query (twice 8) 9 16 = some (original 41 42) := by decide +kernel
example : (twice 1).isSome = false := by decide +kernel

end Production.Delivery.Child.Remap.Tests
