import P3GeneralGatherBacking

namespace Production.Standard.General.Gather.Tests
open PartC Control
set_option autoImplicit false
set_option maxRecDepth 12000

def text : Layout := ⟨.native "string","string",16⟩
def key : Layout := ⟨.native "u8","u8",1⟩
def emptyType : Layout := ⟨.aggregate "struct" [],"Empty",0⟩
def mark : Site := ("values.thor",61,72)
def scalar (n : Nat) : Element key :=
  ⟨⟨⟨⟨"u8",[n],[]⟩,rfl,rfl⟩,fun _ => none⟩,fun _ => none⟩

def header (r : Ref) : Element text :=
  ⟨⟨⟨⟨"string",List.replicate 8 0 ++ [4,0,0,0,0,0,0,0],[(0,r)]⟩,rfl,rfl⟩,
      fun _ => some mark⟩,fun _ => some 7⟩

def a := header ⟨44,2,0⟩
def b := header ⟨45,3,0⟩
def refs (x : Element text) := x.stored.contents.raw.references
def sameByte (x y : Element key) := x.stored.contents.raw.bits == y.stored.contents.raw.bits
def mapped : Target (.pair key text) := .map
def parts : List (List (Element key × Element text)) :=
  [[(scalar 1,a)],[(scalar 1,b),(scalar 2,a)]]

def merged : List (Element key × Element text) :=
  emit mapped sameByte [] parts.flatten

theorem resultTypes :
    output 2 mapped = .map (.native "u8") (.native "string") ∧
    output 0 (Target.constant (t := text)) = .fixed 0 (.native "string") ∧
    output 3 (Target.slice (t := text)) = .slice (.native "string") ∧
    output 3 (Target.set (t := key)) = .set (.native "u8") := ⟨rfl,rfl,rfl,rfl⟩

theorem borrowed :
    merged.map (fun kv => refs kv.2) = [refs b,refs a] ∧
    merged.map (fun kv => kv.2.stored.authority []) = [none,none] ∧
    merged.map (fun kv => kv.2.stored.authority [.backing]) = [some mark,some mark] ∧
    merged.map (fun kv => kv.2.epoch 0) = [some 7,some 7] ∧
    merged.map (fun kv => refs kv.2) ≠ [refs a,refs a] := by decide +kernel

-- Both operands classify as the same key. A value replacement must
-- still distinguish the two *representatives*, even for equal text.
def sameText (_ _ : Element text) := true
def equalKeys : List (Element text × Element key) :=
  emit (.map : Target (.pair text key)) sameText [] [(a,scalar 1),(b,scalar 2)]
def unique : List (Element text) :=
  emit (.set : Target (.single text)) sameText [] [a,b]

theorem representative :
    equalKeys.map (fun kv => (refs kv.1,kv.2.stored.contents.raw.bits)) = [(refs a,[2])] ∧
    unique.map refs = [refs a] ∧ unique.map refs ≠ [refs b] ∧
    (put (fun _ _ : Nat => false) 0 5 [(0,3)]) = [(0,3),(0,5)] := by decide +kernel

theorem orderFreedom :
    Spreads mapped .map [(scalar 1,a),(scalar 2,b)] [((scalar 2).copy,b.copy),((scalar 1).copy,a.copy)] ∧
    ¬Spreads mapped .map [(scalar 1,a),(scalar 2,b)] [(scalar 1,a.copy)] := by
  constructor
  · apply (mapOrder _ _).mpr
    exact ⟨[(scalar 2,b),(scalar 1,a)],List.Perm.swap ..,rfl⟩
  · intro bad
    exact absurd (extentPreserved bad) (by decide)

theorem domains :
    accepts (Target.slice (t := text)) (.array 0) ∧
    accepts (Target.set (t := text)) .set ∧
    accepts (Target.dynamic (t := text)) (.inlineDynamic 5) ∧
    ¬accepts (Target.dynamic (t := text)) .set ∧
    ¬accepts (Target.constant (t := text)) .set := by decide +kernel

theorem overCapacity :
    ¬Spreads (Target.slice (t := text)) (.inlineDynamic 1) [a,b] [a.copy,b.copy] := by
  intro bad
  exact absurd bad.2.1 (by change ¬2 ≤ 1; decide)

def start := claim ⟨Literal.initial,1⟩ 39 3 ⟨"three",[1,3,7],[]⟩
def backing : Backing key :=
  ⟨⟨⟨start.1,3,1⟩,by unfold Sequence.Fits; decide +kernel,rfl⟩,some 3,fun _ _ => none,fun _ _ => none⟩
def readBytes (h : Heap) :=
  (snapshot backing 8 h).map fun xs => xs.map (·.stored.contents.raw.bits)
def changed := writeWindow 8 start.2 start.1 1 ⟨"u8",[9],[]⟩

theorem whenObserved :
    readBytes start.2 = some [[1],[3],[7]] ∧
    changed.bind readBytes = some [[1],[9],[7]] ∧
    readBytes (retire start.2 start.1.base) = none ∧
    readBytes (Flow.reissue start.2 start.1.base 3) = none ∧
    readBytes (replaceBlock start.2 start.1.base 39 3 ⟨"three",[1,3,7],[]⟩).2 = none :=
  by decide +kernel

def zeros : Backing emptyType :=
  ⟨⟨⟨start.1,4,0⟩,by unfold Sequence.Fits; decide +kernel,rfl⟩,some 3,fun _ _ => none,fun _ _ => none⟩
theorem zeroWidth :
    (snapshot zeros 8 start.2).map List.length = some 4 := by decide +kernel

end Production.Standard.General.Gather.Tests
