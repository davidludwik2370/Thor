import P3GeneralMaterialize
import P3GeneralPublicationCases

namespace Production.Standard.General.Staging.Publication.Serial.Tests
open PartC Safety Publication.Tests
open Standard.Graph (keys rewriteValue pointer moved)
set_option autoImplicit false

-- Before promotion both fields denote the same inner string. Afterwards
-- they have identical bytes but two different owner records.
def a : Window := ⟨first,1,true,some 1⟩
def b : Window := ⟨second,1,true,some 2⟩
def deliveries : Ledger := [⟨a,a⟩,⟨a,b⟩]

theorem occurrence {p r} (hit : At host [root first] p r) :
    (p = [0,0] ∨ p = [0,1]) ∧ r = first := by
  induction hit with
  | @root i x j off r get ref =>
    cases i with
    | succ => simp at get
    | zero =>
      cases Option.some.inj get
      cases j with
      | zero => exact ⟨.inl rfl,(congrArg Prod.snd (Option.some.inj ref)).symm⟩
      | succ j =>
        cases j with
        | zero => exact ⟨.inr rfl,(congrArg Prod.snd (Option.some.inj ref)).symm⟩
        | succ => simp [root] at ref
  | child prev read edge ih =>
    obtain ⟨_,rfl⟩ := ih
    change some payloadBits = some _ at read
    cases read
    simp [payloadBits] at edge

theorem checkedTree : Output host host [root first] image.value deliveries := by
  refine ⟨⟨?_,?_,?_,captured.tree⟩,?_,by decide⟩
  · intro p r hit
    rcases occurrence hit with ⟨rfl|rfl,rfl⟩
    · exact ⟨⟨a,a⟩,List.mem_cons_self,rfl,.root rfl rfl⟩
    · exact ⟨⟨a,b⟩,List.mem_cons_of_mem _ List.mem_cons_self,rfl,.root rfl rfl⟩
  · intro p r hit
    rcases paths hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨⟨a,a⟩,List.mem_cons_self,rfl,.root rfl rfl⟩
    · exact ⟨⟨a,b⟩,List.mem_cons_of_mem _ List.mem_cons_self,rfl,.root rfl rfl⟩
  · intro d hit
    simp [deliveries] at hit
    rcases hit with rfl|rfl
    · exact ⟨[0,0],.root rfl rfl,.root rfl rfl⟩
    · exact ⟨[0,1],.root rfl rfl,.root rfl rfl⟩
  · intro d hit
    simp [deliveries] at hit
    rcases hit with rfl|rfl
    · exact ⟨rfl,rfl,⟨1,rfl,rfl⟩,payloadBits,rfl,rfl⟩
    · exact ⟨rfl,rfl,⟨2,rfl,rfl⟩,payloadBits,rfl,rfl⟩

theorem delivered :
    cells host deliveries = some image.cells ∧
    Materialized host empty result image copies Publication.Tests.restored := by
  refine ⟨rfl,Serial.restored checkedTree rfl ?_ (by decide) ⟨?_,?_⟩ ?_⟩
  · simp [copies,keys]
  · simp [copies,empty,result,left,right]
  · simp [copies,left,right]
  · exact ⟨by simp [Fresh,empty,Literal.initial],
      by simp [Fresh,result,left,right],rfl,fun _ => 9,rfl⟩

theorem missing :
    cells {host with shared := {host.shared with objects := [(first,payloadBits)]}} deliveries =
      none ∧ ¬Output host host [root first] image.value [⟨a,a⟩] := by
  refine ⟨rfl,?_⟩
  intro out
  have needed : second ∈ bases [⟨a,a⟩] :=
    (domain out _).mpr ⟨[0,1],.root rfl rfl⟩
  exact (by decide : second ∉ bases [⟨a,a⟩]) needed

theorem wrongCopy :
    ¬Materialized host empty result image copies (rewriteValue copies (root first)) := by
  intro duplicate
  have eq := separate duplicate.image duplicate.movedCells
    (p := [0,0]) (a := left) (q := [0,1]) (b := left) (.root rfl rfl) (.root rfl rfl) rfl
  contradiction

theorem cycle :
    ¬Captured {host with shared := {host.shared with objects := [(first,root first)]}}
      ⟨pointer first,[(first,root first)]⟩ := by
  intro serial
  have bad := serial.tree [0,0] [0,0,0] first first (.root rfl rfl)
    (.child (v := root first) (.root rfl rfl) rfl rfl) rfl
  contradiction

-- Reusing the cached image at the same allocation site issues separate
-- generations even when comparing different positions across evaluations.
def mapping (h : Heap) := reserve 2 h.next (bases deliveries)
def next (h : Heap) := install h image.cells (mapping h) (fun _ => 9)
def output (h : Heap) := rewriteValue (mapping h) image.value

theorem builds {h : Heap} (good : Fresh h) :
    Materialized host h (next h) image (mapping h) (output h) :=
  Serial.allocate (cs := image.cells) checkedTree good rfl 2 (fun _ => 9)

theorem twoEvaluations :
    let h := next empty
    ∃ w : Window, w.owns (next h).shared ∧
      At (next h) [output h] [0,1] w.base ∧
      ¬sameAllocation (moved (mapping empty) first) w.base := by
  intro h
  have one := builds (h := empty) (by simp [Fresh,empty,Literal.initial])
  have two := builds (h := h) one.frame.2.1
  have firstPath := (forward one.image one.movedCells (p := [0,0]) (a := first) (.root rfl rfl)).2
  have secondPath := (forward two.image two.movedCells (p := [0,1]) (a := second) (.root rfl rfl)).2
  obtain ⟨w,base,owned,_⟩ := owner two secondPath
  exact ⟨w,owned,base.symm ▸ secondPath,by rw [base]; exact repeatUse one two firstPath secondPath⟩

theorem emptyBacking :
    next empty ≠ empty ∧ reserve 2 empty.next [] = [] ∧
    install empty [] [] (fun _ => 9) = empty := by
  exact ⟨by decide,rfl,rfl⟩

end Production.Standard.General.Staging.Publication.Serial.Tests
