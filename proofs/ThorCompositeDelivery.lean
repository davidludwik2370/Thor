import ThorCompositePublication

/- Strict delivery. Code references a position, never an expression as a
   lookup key. Check every region of the requested kind, including dead
   arms. The physical interpreter can only read the delivered bytes. -/
namespace ThorCompositeDelivery
open ThorInput (Bytes)
open ThorPrintOrigins (Image Origin marks text)
open ThorPrintBoundary (Output extract project)
open ThorPrintSyntax (Form tree)
open ThorPrintExecution (parse recover)
open ThorCompositeMachine (Context Pair Correct Entry Installed write imported
  writes calls layer enclosed original machine nested)
open ThorCompositionPilot (World)
open ThorExpressions (Sig Pack Engine Link Value extend combine)
open ThorHelperCode (Runtime finish)
open ThorInvokeHistory (Stable Completes Diverges)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev Place := String × String × Nat × Nat × Origin
abbrev Need := Place × List String × Form
abbrev Placed := Place × Bytes

def regions (img : Image) (tag : String) (f : Output) : List Placed :=
  ((marks img 0 f.2.2).filter (fun m => m.2.2.1 == tag)).map fun (a,b,_,o) =>
    ((f.1,f.2.1,a,b,o),extract (text img f.2.2) a b)

def readFiles (img : Image) (tag : String) (fs : List Output) := fs.flatMap (regions img tag)

theorem disk {img tag fs r} (mem : r ∈ readFiles img tag fs) (cfg) :
    ∃ raw, (⟨r.1.1,r.1.2.1,raw⟩ : ThorFrontDiscovery.Entry) ∈
      ThorFrontDiscovery.files (project cfg img fs) ∧
      r.2 = extract raw r.1.2.2.1 r.1.2.2.2.1 ∧
      r.1.2.2.1 ≤ r.1.2.2.2.1 ∧ r.1.2.2.2.1 ≤ raw.length := by
  obtain ⟨⟨dir,name,f⟩,hf,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨a,b,k,o⟩,hm,rfl⟩ := List.mem_map.mp h
  obtain ⟨pre,inner,post,eq,ha,hb⟩ :=
    ThorPrintOrigins.annotated (List.mem_filter.mp hm).1
  refine ⟨_,ThorPrintBoundary.file hf,rfl,?_,?_⟩
  · simp [hb]
  · simp [eq,hb,ha]

def ordered (next : Nat) : List Placed → Bool
  | [] => true
  | ((_,_,a,b,_),_)::xs => decide (next ≤ a ∧ a < b) && ordered b xs

def compareRows : List Need → List Placed → Bool
  | [],[] => true
  | (site,ds,x)::ns,(s,b)::bs =>
    site == s && parse b == some (ds,tree x) && compareRows ns bs
  | _,_ => false

def accept (img : Image) (tag : String) (fs : List Output) (ns : List Need) :=
  decide (fs.map (fun f => (f.1,f.2.1))).Nodup &&
    fs.all (fun f => ordered 0 (regions img tag f)) && compareRows ns (readFiles img tag fs)

-- The observer specifies nonempty pairwise disjoint intervals and a
-- positional correspondence. This excludes an unchecked suffix on
-- either side, even where two expressions happen to have equal trees.
def lo (r : Placed) := r.1.2.2.1
def hi (r : Placed) := r.1.2.2.2.1
def intervals (xs : List Placed) :=
  (∀ x ∈ xs, lo x < hi x) ∧ xs.Pairwise (fun x y => hi x ≤ lo y)

theorem ordered_iff (xs next) :
    ordered next xs ↔ (∀ x ∈ xs, next ≤ lo x) ∧ intervals xs := by
  induction xs generalizing next with
  | nil => simp [ordered,intervals]
  | cons x xs ih =>
    rcases x with ⟨⟨d,f,a,b,o⟩,bs⟩
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq,ih,intervals,List.forall_mem_cons,
      List.pairwise_cons,lo,hi]
    constructor
    · rintro ⟨⟨le,lt⟩,h,rest⟩
      exact ⟨⟨le,fun y m => Nat.le_trans (Nat.le_trans le (Nat.le_of_lt lt)) (h y m)⟩,⟨lt,rest.1⟩,h,rest.2⟩
    · rintro ⟨⟨le,_⟩,⟨lt,rest⟩,h,pairs⟩
      exact ⟨⟨le,lt⟩,h,rest,pairs⟩

def matchesSlot (n : Need) (b : Placed) :=
  n.1 = b.1 ∧ parse b.2 = some (n.2.1,tree n.2.2)

def aligned (ns : List Need) (bs : List Placed) :=
  ns.length = bs.length ∧ ∀ row ∈ ns.zip bs, matchesSlot row.1 row.2

theorem compared (ns bs) : compareRows ns bs ↔ aligned ns bs := by
  induction ns generalizing bs with
  | nil => cases bs <;> simp [compareRows,aligned]
  | cons n ns ih =>
    rcases n with ⟨k,o,x⟩
    cases bs with
    | nil => simp [compareRows,aligned]
    | cons b bs =>
      rcases b with ⟨t,raw⟩
      simp only [compareRows,Bool.and_eq_true,beq_iff_eq,ih,aligned,List.length_cons,
        Nat.succ.injEq,List.zip_cons_cons,List.forall_mem_cons,matchesSlot]
      exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

theorem admission (img tag fs ns) : accept img tag fs ns ↔
    (fs.map (fun f => (f.1,f.2.1))).Nodup ∧
    (∀ f ∈ fs, intervals (regions img tag f)) ∧
    aligned ns (readFiles img tag fs) := by
  simp [accept,ordered_iff,compared,List.all_eq_true,and_assoc]

theorem position {ns bs} (yes : compareRows ns bs) (i : Fin ns.length) :
    ∃ b, bs[i.val]? = some (ns[i].1,b) ∧ parse b = some (ns[i].2.1,tree ns[i].2.2) := by
  induction ns generalizing bs with
  | nil => exact Fin.elim0 i
  | cons n ns ih =>
    cases bs with
    | nil => contradiction
    | cons r bs =>
      rcases n with ⟨s,o,x⟩
      rcases r with ⟨k,raw⟩
      simp only [compareRows,Bool.and_eq_true,beq_iff_eq] at yes
      obtain ⟨i,lt⟩ := i
      cases i with
      | zero => exact ⟨raw,by simp [yes.1.1],yes.1.2⟩
      | succ j => exact ih yes.2 ⟨j,Nat.lt_of_succ_lt_succ lt⟩

-- The slot type bounds every use, even in a body constructed for a
-- runtime frame. Erasing the bound leaves just a position in the image.
abbrev Slot (A : Type) := Sig × (Pack → ThorCompositePrint.Context) × A
def erase {n} (slot : Slot (Fin n)) : Slot Nat := (slot.1,slot.2.1,slot.2.2.val)

def src (rt : Runtime) (ns : List Need) : Engine World (Slot (Fin ns.length)) :=
  ⟨Prod.fst,fun s =>
    let entry := ns[s.2.2]
    (ThorCompositePrint.engine (ThorCompositePrint.original rt)).run
      ⟨s.1,s.2.1,entry.2.1,entry.2.2⟩⟩

def dst (rt : Runtime) (bs : List Placed) : Engine World (Slot Nat) :=
  ⟨Prod.fst,fun s xs w => if xs.map Value.ty == s.1.args then
    let c := s.2.1 xs
    match bs[s.2.2]?.bind (fun e => recover c.atom c.op c.skip c.release e.2) with
    | some code => finish s.1.results 1
        (ThorHelperEffects.bind (ThorRenderExecution.execute rt code w) c.store)
    | none => .leave 1 w
  else .leave 1 w⟩

theorem execution {ns bs} (yes : compareRows ns bs) (rt) :
    Link (src rt ns) (dst rt bs) erase := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro s
    exact (ThorCompositePrint.linked rt).typed
      ⟨s.1,s.2.1,ns[s.2.2].2.1,ns[s.2.2].2.2⟩
  · intro s xs w
    obtain ⟨b,atSlot,decoded⟩ := position yes s.2.2
    have converted := ThorPrintExecution.execution decoded
      (s.2.1 xs).atom (s.2.1 xs).op (s.2.1 xs).skip (s.2.1 xs).release rt
    obtain ⟨code,found,eq⟩ := Option.map_eq_some_iff.mp converted
    simp only [dst,erase,atSlot,Option.bind_some,found,eq,src,ThorCompositePrint.engine,
      ThorCompositePrint.original]

abbrev Ops (A : Type) := Sum ThorHelperProgram.Op
  (Sum ThorCompositeStorage.Batch (Sum ThorCompositeProject.Port (Slot A)))
abbrev Code := Sum ThorHelperProgram.Native
  (Sum ThorCompositeStorage.Batch (Sum ThorCompositeProject.Port (Slot Nat)))

def pair (ctx : Context) (ns : List Need) (bs : List Placed) : Pair (Ops (Fin ns.length)) Code :=
  ⟨fun l n c => extend (ThorHelperProgram.source ctx.runtime ctx.math c)
      (extend (write false) (extend (imported false ctx.workspace l n) (src ctx.runtime ns))),
   fun l n c => extend (ThorHelperProgram.target ctx.runtime ctx.math c)
      (extend (write true) (extend (imported true ctx.workspace l n) (dst ctx.runtime bs))),
   fun c => Sum.map (ThorHelperProgram.emit c) (Sum.map id (Sum.map id erase))⟩

theorem foundation {ns bs} (yes : compareRows ns bs) (ctx) : Correct (pair ctx ns bs) := by
  refine ⟨fun l n c => combine (ThorHelperProgram.supported ctx.runtime ctx.math c)
    (combine writes (combine (calls ctx.workspace l n) (execution yes ctx.runtime))),?_⟩
  rintro l n i j cfg (x|b|p|_) xs w
  · exact .inl rfl
  · exact .inl rfl
  · exact (ThorCompositeProject.call ctx.workspace p xs w).2 l n i j
  · exact .inl rfl

def In (size : Nat) : Nat → Type
  | 0 => Ops (Fin size)
  | n+1 => Sum (In size n) (Entry (In size n))

def Out : Nat → Type
  | 0 => Code
  | n+1 => Sum (Out n) (Installed (Out n))

def engines (ctx : Context) (ns : List Need) (bs : List Placed) :
    (n : Nat) → Pair (In ns.length n) (Out n)
  | 0 => pair ctx ns bs
  | n+1 => layer ctx.math (engines ctx ns bs n)

theorem strict {img tag fs ns} (yes : accept img tag fs ns) (ctx n cfg) :
    let bs := readFiles img tag fs
    let p := engines ctx ns bs n
    ((ThorFrontDiscovery.files (project cfg img fs)).map ThorFrontDiscovery.Entry.key).Nodup ∧
    (∀ f ∈ fs, intervals (regions img tag f)) ∧ ns.length = bs.length ∧
    (∀ i : Fin ns.length, ∃ b raw, bs[i.val]? = some (ns[i].1,b) ∧
      parse b = some (ns[i].2.1,tree ns[i].2.2) ∧
      (⟨ns[i].1.1,ns[i].1.2.1,raw⟩ : ThorFrontDiscovery.Entry) ∈
        ThorFrontDiscovery.files (project cfg img fs) ∧
      b = extract raw ns[i].1.2.2.1 ns[i].1.2.2.2.1) ∧
    ∀ ds call xs w,
      let a := original p.read ctx.math ds call xs w
      let b := machine p.step ctx.math (ThorInvokeProgram.compile p.emit ds)
        (ThorInvokeProgram.prepare call) xs w
      a = b ∧ Stable b ∧ (Diverges b ↔ ¬∃ r, Completes a r) := by
  obtain ⟨unique,separate,eq,_⟩ := (admission ..).mp yes
  unfold accept at yes
  have ok := (Bool.and_eq_true_iff.mp yes).2
  refine ⟨?_,separate,eq,fun i => ?_,fun ds call xs w => ?_⟩
  · have all (xs : List ThorFrontDiscovery.Entry) : xs.filter (fun _ => true) = xs := by
      induction xs <;> simp_all
    simpa [ThorFrontDiscovery.files,project,Function.comp_def,all,ThorFrontDiscovery.Entry.key] using unique
  · obtain ⟨b,h,e⟩ := position ok i
    obtain ⟨raw,member,eq,_⟩ := disk (List.mem_of_getElem? h) cfg
    exact ⟨b,raw,h,e,member,eq⟩
  · have all : Correct (engines ctx ns (readFiles img tag fs) n) := by
      clear ds
      induction n with
      | zero => exact foundation ok ctx
      | succ n ih => exact enclosed ih ctx.math
    obtain ⟨same,stable⟩ := nested all ctx.math ds call xs w
    dsimp only
    rw [same]
    exact ⟨rfl,stable,ThorInvokeHistory.outcome stable⟩

end ThorCompositeDelivery
