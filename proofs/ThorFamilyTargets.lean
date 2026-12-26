import ThorFamilyNames

/- An independent, exhaustive list of identifier sites and expected
   targets. The file resolver uses pairs, the project uses file 0 and
   the same pairs. Neither reader is used to construct the expectation. -/
namespace ThorFamilyTargets
open ThorFamilyRegistry
open ThorFamilyBindings (mainId)
open ThorFamilyNames (Both)
open ThorFamilyRead (Prev lengthOf)
open ThorFamilyLocals (locals)
open ThorFamilyLookup (table)
open ThorFamilyProject (slot lookup lift)
open ThorFamilyRoles (Segment)
open ThorFamilyLex (next pivot)
open ThorFamilyBody (close)
open ThorFamilyRows (body header entry)
open ThorFamilyUses (localSlot)
open ThorScalar (File Step admissible well)
open ThorIndexFrontend (Wire)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

abbrev Key := Nat × Nat
abbrev Answer := Nat × Option Key
abbrev Observation := Nat × Option Key × ThorFrontProject.Answer

def predicted (a : Answer) : Observation := (a.1,a.2,lift a.2)

def observe (lib : Bool) (f : File) (i : Nat) (w : Wire) : List Observation :=
  w.zipIdx i |>.filterMap fun (r,n) =>
    if ["Ident","PolyType","Selector"].contains r.kind then some (n,slot lib f n,lookup lib f n)
    else none

-- Predict the attribute collision directly from the source bytes.
def exportSlot (f : File) : Option Key :=
  if f.symbol = ThorScalar.ascii "export" then some (1,4) else none

theorem spelling {lib f} (ok : admissible lib f) :
    ThorFamilyAttribute.expected f = exportSlot f := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  have name : label f.symbol = "export" ↔ f.symbol = ThorScalar.ascii "export" :=
    ⟨fun e => ThorFamilyRegistry.inj ok.1.1.1.1.2 (by decide) e,fun e => by rw [e]; rfl⟩
  simp only [ThorFamilyAttribute.expected,exportSlot,name]

def start (lib : Bool) (f : File) : List Answer :=
  let i := o lib
  (if lib then [(3,exportSlot f)] else []) ++
  [(i-1,some (1,i-1)),(i+4,some (i+3,i+4)),(i+5,none),(i+8,none)]

def reads : Nat → Key → Nat → List Answer
  | i,prev,0 => [(i+1,some prev)]
  | i,prev,n+1 => (i+1,some (i,i+1))::(i+4,some prev)::reads (i+5) (i,i+1) n

def finish (lib : Bool) (f : File) : List Answer :=
  let j := mainId lib f
  if lib then [] else [(j+1,some (j,j+1))]

def expected (lib f) :=
  let i := o lib
  start lib f ++ reads (i+10) (i+3,i+4) f.steps.length ++ finish lib f

theorem count (lib f) : (expected lib f).length = 2*f.steps.length + 6 := by
  have size (n i b) : (reads i b n).length = 2*n+1 := by
    induction n generalizing i b with
    | zero => rfl
    | succ n ih => simp only [reads,List.length_cons,ih]; omega
  cases lib <;> simp [expected,start,finish,size] <;> omega

theorem join (lib f i a b) : observe lib f i (a++b) =
    observe lib f i a ++ observe lib f (i+a.length) b := by
  rw [observe,List.zipIdx_append,List.filterMap_append]; rfl

theorem useSite {lib f i x p j k} (valid : ThorScalar.name x)
    (r : (wire lib f)[i]? = some (ThorFamilyRows.ident (ThorFamilyWords.token x p) j))
    (use : ThorSemanticArithmetic.useOf (ThorFamilyReader.file lib f) i k) :
    Both lib f i (some k) := by
  have h : slot lib f i = some k :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp use).1).2
  exact ⟨h,ThorFamilyProject.found r rfl (lengthOf valid j p) (real valid).2.1 (real valid).1 h⟩

theorem inside {lib f i p x b xs used} (ok : admissible lib f) (good : well used xs)
    (seg : Segment (wire lib f) i (body p x xs i (o lib+9)))
    (prev : Prev lib f x i p b) (bound : o lib+10 ≤ i)
    (registered : ∀ k ∈ locals (o lib+9) i xs, k ∈ table (input lib f)) :
    observe lib f i (body p x xs i (o lib+9)) =
      (reads i (b.decl,b.nameId) xs.length).map predicted := by
  induction xs generalizing used i b x p with
  | nil =>
    have h := useSite prev.valid (seg.get 1 rfl) (ThorFamilyUses.result ok seg prev)
    change [(i+1,slot lib f (i+1),lookup lib f (i+1))] = _
    rw [h.1,h.2]; rfl
  | cons a as ih =>
    simp only [well,Bool.and_eq_true_iff] at good
    rw [body] at seg
    obtain ⟨here,rest⟩ := seg.split
    change Segment _ (i+5) _ at rest
    have mem : localSlot lib i a ∈ table (input lib f) := registered _ List.mem_cons_self
    have valid := good.1.1.1.1
    have adv := ThorFamilyUses.advance ok here bound valid mem
    have tail := ih good.2 rest adv (by omega) (fun k m => registered k (List.mem_cons_of_mem _ m))
    have rhs := useSite prev.valid (here.get 4 rfl) (ThorFamilyUses.rhs ok here prev)
    have self : slot lib f (i+1) = some (i,i+1) := ThorFamilyUses.self ok here valid mem
    have own := ThorFamilyProject.found (lib:=lib) (f:=f) (here.get 1 rfl) rfl (lengthOf valid i _)
      (real valid).2.1 (real valid).1 self
    rw [body,join,show (ThorFamilyRows.binding p x a i (o lib+9)).length = 5 from rfl,tail]
    change [(i+1,slot lib f (i+1),lookup lib f (i+1)),
      (i+4,slot lib f (i+4),lookup lib f (i+4))] ++ _ = _
    rw [rhs.1,rhs.2,self,own]; rfl

theorem opening {lib f} (ok : admissible lib f) :
    observe lib f 0 (header lib f) = (start lib f).map predicted := by
  have a := ThorFamilyNames.function ok
  have b := ThorFamilyNames.parameter ok
  have ⟨c,d⟩ := ThorFamilyNames.ints ok
  have reshape : observe lib f 0 (header lib f) =
      (if lib then [(3,slot lib f 3,lookup lib f 3)] else []) ++
      [(o lib-1,slot lib f (o lib-1),lookup lib f (o lib-1)),
       (o lib+4,slot lib f (o lib+4),lookup lib f (o lib+4)),
       (o lib+5,slot lib f (o lib+5),lookup lib f (o lib+5)),
       (o lib+8,slot lib f (o lib+8),lookup lib f (o lib+8))] := by cases lib <;> rfl
  rw [reshape,a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]
  cases lib
  · rfl
  · rw [ThorFamilyAttribute.lexical ok,ThorFamilyAttribute.both ok,spelling ok]
    rfl

theorem closing {lib f} (ok : admissible lib f) :
    observe lib f (mainId lib f) (if lib then [] else entry (close (pivot lib f) f.param f.steps)
      (15+f.steps.length*5)) = (finish lib f).map predicted := by
  cases lib
  · have h := ThorFamilyNames.entry ok
    let j := mainId false f
    change [(j+1,slot false f (j+1),lookup false f (j+1))] = _
    rw [h.1,h.2]; rfl
  · rfl

theorem complete {lib f} (ok : admissible lib f) :
    observe lib f 0 (wire lib f) = (expected lib f).map predicted := by
  have hp : (header lib f).length = o lib+10 := by cases lib <;> rfl
  have h := inside ok (Bool.and_eq_true_iff.mp ok).2 (segments lib f).2.1
    (ThorFamilyRead.start ok) (Nat.le_refl _) (by
      intro k m
      rw [ThorFamilyBindings.registered ok]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ m)))
  have endEq := closing ok
  unfold mainId at endEq
  rw [wire,input,ThorFamilyWire.resolved,ThorFamilyRows.rows,join,join,List.length_append,
    hp,ThorFamilyRows.count,Nat.zero_add,Nat.zero_add,opening ok,endEq]
  rw [show (ThorFamilyPlan.derived lib f).owner = o lib from rfl,h]
  rw [expected,List.map_append,List.map_append]
  rfl

end ThorFamilyTargets
