import P3GatherCases
import P3PathDelivery

namespace Production.Standard.Packages.Constructed
open PartC Flow Flow.Path
open Calibration (visit)
set_option autoImplicit false
set_option maxRecDepth 95000
set_option maxHeartbeats 65000000

def sampleDriver (s : String) : Option Calls.Package := do
  let src ← visit s
  guard (src.code.flatMap (fun f => f.2.errors)).isEmpty
  let w ← Stage.replay 120 (Stage.schedule src.code)
  guard (w.events.isEmpty && (w.code.lookup "main").isSome)
  return w.code

def recheck (n : Nat) (trace : List Site) :=
  (sampleDriver staleSet).any (fun m => witness (Calls.machine m) ⟨⟨[],[]⟩,List.replicate n 0,0⟩ trace)

-- Same complete path as the ordinary JSON trace. Deleting the two
-- local bindings leaves a valid subsequence with the correct last site.
def shortSet := [(39,112),(53,70),(80,89),(103,109)].map site

theorem shownSet : recheck 15 firstSet ∧ recheck 15 shortSet := by decide +kernel

def scrambled := [(39,112),(80,89),(53,70),(103,109)].map site
def repeated := [(80,89),(80,89),(103,109)].map site
def otherFile := firstSet.dropLast ++ [("/p/other.thor",103,109)]
def shifted := firstSet.dropLast ++ [site (103,110)]

theorem changedTrace :
    [scrambled,repeated,otherFile,shifted,firstSet.dropLast,[]].all
      (fun trace => !recheck 15 trace) ∧
    !recheck 14 firstSet ∧ !recheck 16 firstSet := by decide +kernel

end Production.Standard.Packages.Constructed

namespace Production.Standard.Flow.Path.Cases
open PartC Vetting
set_option autoImplicit false

def pos (i : Nat) : Site := ("file.thor",i,i+1)

-- The first choice can stop, take an opaque edge, or visit one source
-- site repeatedly. A later operation cannot turn an opaque prefix into
-- a definite witness.
def sample : Machine where
  Control := Nat
  pointerBytes := 8
  positive := by decide
  start _ := some 0
  next q n :=
    if q = 0 && n = 0 then .stop (.returned [])
    else if n = 1 then .opaque (pos 4) none 1
    else if n = 2 then .advance (some (pos 2)) none (q+1)
    else if n = 3 then .advance none none (q+1)
    else .indirect (pos 7) none q

def pick (ns : List Nat) (last : Nat) : Witness := ⟨⟨[],[]⟩,ns,last⟩

theorem branches :
    clear sample (pick [] 0) ∧
    ¬clear sample (pick [] 1) ∧
    ¬witness sample (pick [] 1) [pos 4] ∧
    ¬witness sample (pick [1] 4) [pos 4,pos 7] ∧
    ¬witness sample (pick [0] 4) [pos 7] ∧
    witness sample (pick [2,3,2] 4) [pos 2,pos 2,pos 7] ∧
    ¬witness sample (pick [2,3] 4) [pos 2,pos 2,pos 7] := by decide +kernel

theorem exposed : ¬Safe (memory sample) :=
  fun h => incompatible h (failure.mpr ⟨_,branches.2.2.2.2.2.1⟩)

-- A source which fails only for an impossible input used to admit
-- a spurious failure path. The variant at 255 must still be reported.
def boundary (n : Nat) : Machine where
  Control := Bool
  pointerBytes := 8
  positive := by decide
  start
    | .start _ s => some (s.external == [n])
    | _ => none
  next fail _ :=
    if fail then .indirect (pos 7) none false else .stop (.returned [])

def feed (bs : ThorInput.Bytes) : Witness := ⟨⟨[],bs⟩,[],0⟩

theorem startupCases :
    witness (boundary 255) (feed [255]) [pos 7] ∧
    witness (boundary 0) (feed [0]) [pos 7] ∧
    ¬witness (boundary 256) (feed [256]) [pos 7] ∧
    (admit sample ⟨[],[255,0,1]⟩).isSome ∧
    (admit sample ⟨[],[255,256,1]⟩).isNone ∧
    (admit sample ⟨[],[0,257]⟩).isNone := by decide +kernel

theorem realByte : Failure (memory (boundary 255)) [pos 7] :=
  failure.mpr ⟨_,startupCases.1⟩

theorem noPhantom {n : Nat} (outside : 256 ≤ n) : Safe (memory (boundary n)) := by
  apply invariant (fun _ _ => rfl)
  · exact ⟨_,[],[],emptyInput,rfl⟩
  · rintro q ⟨args,stdin,bytes,eq⟩
    have ne : stdin ≠ [n] := by
      rintro rfl
      exact Nat.not_lt.mpr outside (bytes n List.mem_cons_self)
    change some ((_,stdin == [n]) : Config (boundary n)) = some q at eq
    cases eq
    refine ⟨1,⟨[],.returned [],{Literal.initial with external := stdin}⟩,?_⟩
    simp only [beq_eq_false_iff_ne.mpr ne]
    rfl

end Production.Standard.Flow.Path.Cases
