import ThorLink

/- Bind the linked theorem to a workspace inventory. Actual directory
   enumeration, suffix selection, bytes and lexical decoding are inputs.
   A file omitted from the proof or replayed twice must not disappear in a
   set conversion. Excluded files are accounted for but never providers. -/
namespace ThorWorkspace
open ThorLink

structure Member where
  dir : List String
  stem : String
  native : Bool

def Member.path (m : Member) (dst : Bool) : String :=
  String.intercalate "/" (m.dir ++ [m.stem ++ if dst || m.native then ".odin" else ".thor"])

def Member.pkg (m : Member) := if m.dir.isEmpty then "main" else String.intercalate "/" m.dir

def Member.valid (m : Member) : Bool :=
  (m.dir.isEmpty || m.pkg != "main") &&
  (m.stem :: m.dir).all fun s => s != "" && s != "." && s != ".." && !s.toList.contains '/'

def consistent (f g : File) : Bool := (f.pkg == g.pkg) == (f.declared == g.declared)

def fits (m : Member) (u : Bundle) : Prop :=
  m.pkg = u.file.pkg ∧ (m.native = true → u.source = u.target)

instance (m u) : Decidable (fits m u) := by unfold fits; infer_instance

def Checked (active excluded : List Member) (src dst : List String) (us : List Bundle) : Prop :=
  let all := active ++ excluded
  src = all.map (·.path false) ∧ dst = all.map (·.path true) ∧
  src.Nodup ∧ dst.Nodup ∧ all.all Member.valid ∧
  active.length = us.length ∧
  (active.zip us).all (fun (m,u) => decide (fits m u)) ∧
  us.all (fun u => us.all (fun v => consistent u.file v.file))

instance (a e s t us) : Decidable (Checked a e s t us) := by unfold Checked; dsimp only; infer_instance

theorem inventory {a e s t us} (h : Checked a e s t us) :
    s.Nodup ∧ t.Nodup ∧ s.length = t.length ∧ t.length = us.length + e.length ∧
    ∀ pair ∈ a.zip us, fits pair.1 pair.2 := by
  rcases h with ⟨rfl,rfl,hs,ht,_,len,hit,_⟩
  exact ⟨hs,ht,by simp,by simp [len],fun pair mem =>
    of_decide_eq_true (List.all_eq_true.mp hit pair mem)⟩

theorem names {a e s t us} (h : Checked a e s t us) (u v : Bundle)
    (hu : u ∈ us) (hv : v ∈ us) :
    u.file.pkg = v.file.pkg ↔ u.file.declared = v.file.declared := by
  have eq := List.all_eq_true.mp (List.all_eq_true.mp h.2.2.2.2.2.2.2 u hu) v hv
  simp only [consistent,beq_iff_eq] at eq
  simp only [← beq_iff_eq (a := u.file.pkg), ← beq_iff_eq (a := u.file.declared),eq]

theorem project {a e s t us mode root} (h : Checked a e s t us) (l : Linked us mode root) :
    s.Nodup ∧ t.Nodup ∧ t.length = us.length + e.length ∧
    (∀ pair ∈ a.zip us, pair.1.pkg = pair.2.file.pkg ∧
      AcceptedIn (us.map Bundle.file) pair.2.source pair.2.target pair.2.file) ∧
    (∀ r fuel d, execute (us.map Bundle.file) r true fuel d =
                 execute (us.map Bundle.file) r false fuel d) := by
  obtain ⟨hs,ht,_,len,ok⟩ := inventory h
  refine ⟨hs,ht,len,?_,calls _⟩
  intro pair mem
  exact ⟨(ok pair mem).1,(entry us mode root l).1 _ (List.of_mem_zip mem).2⟩

-- The graph judgment is weaker than Checked + Linked and can be run even
-- when a procedure body has no translation proof. A generated qualifier
-- may only repeat an existing local edge of that very file.
structure View where
  member : Member
  source : String
  target : String
  before : String
  after : String
  relative : List String
  direct : List String
  extra : List String

def View.edges (v : View) :=
  v.relative.map fun p => (ThorLibrary.Dep.mk p "" 0 []).key v.member.pkg

def View.ok (v : View) (vs : List View) : Bool :=
  v.member.valid && v.member.path false == v.source && v.member.path true == v.target &&
  v.before == v.after && ((v.member.pkg == "main") == (v.before == "main")) &&
  vs.all (fun w => ((v.member.pkg == w.member.pkg) == (v.before == w.before))) &&
  v.direct == v.edges &&
  v.extra.all (fun d => v.direct.contains d) &&
  v.direct.all (fun d => d != "main" && d != "" && vs.any (fun w => w.member.pkg == d))

def Closed (vs : List View) : Prop :=
  (vs.map View.source).Nodup ∧ (vs.map View.target).Nodup ∧
  vs.any (fun v => v.member.pkg == "main") ∧ vs.all (fun v => v.ok vs)

instance (vs) : Decidable (Closed vs) := by unfold Closed; infer_instance

theorem edges {vs} (h : Closed vs) (v) (hv : v ∈ vs) :
    v.direct = v.edges ∧
    (∀ d ∈ v.extra, d ∈ v.edges) ∧
    (∀ d ∈ v.edges, ∃ w ∈ vs, w.member.pkg = d) := by
  have ok := List.all_eq_true.mp h.2.2.2 v hv
  simp only [View.ok,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq,
    List.contains_iff_mem] at ok
  have eq := ok.1.1.2
  exact ⟨eq,fun d hd => eq ▸ ok.1.2 d hd,fun d hd => (ok.2 d (eq.symm ▸ hd)).2⟩

def graph (vs : List View) (dst : Bool) :=
  vs.map fun v => (v.member.pkg, if dst then v.after else v.before,
                     if dst then v.direct else v.edges)

theorem compose {vs} (h : Closed vs) :
    graph vs false = graph vs true ∧
    (vs.map View.source).Nodup ∧ (vs.map View.target).Nodup := by
  refine ⟨List.map_congr_left ?_, h.1, h.2.1⟩
  intro v hv
  have ok := List.all_eq_true.mp h.2.2.2 v hv
  simp only [View.ok,Bool.and_eq_true,beq_iff_eq] at ok
  simp [(edges h v hv).1,ok.1.1.1.1.1.2]

-- The imported intervals are byte offsets, never character offsets.
-- Keep both endpoints: rebuilding starts from lengths could hide gaps.
def chain (lo hi : Nat) : List (Nat × Nat) → Bool
  | [] => lo == hi
  | (a,b) :: more => lo == a && decide (a < b) && chain b hi more

def covers (i : Nat) (s : Nat × Nat) : Bool := decide (s.1 ≤ i ∧ i < s.2)

theorem partition (lo hi : Nat) (xs : List (Nat × Nat)) (h : chain lo hi xs) :
    lo ≤ hi ∧ ∀ i, (xs.filter (covers i)).length = if lo ≤ i ∧ i < hi then 1 else 0 := by
  induction xs generalizing lo with
  | nil =>
    simp [chain] at h
    subst lo
    simp
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [chain,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨le,more⟩ := ih b h.2
    have left := h.1.1
    have width := h.1.2
    constructor
    · omega
    intro i
    rw [List.filter_cons]
    simp only [covers,decide_eq_true_eq] at *
    split <;> simp only [List.length_cons,more] <;> split <;> split <;> omega

-- Keep the indices opaque to unification. Two different successful chain
-- decisions both reduce to true. Inferring a list from that equality could
-- silently drop a repeated prefix at the join.
structure Block (lo hi : Nat) (xs : List (Nat × Nat)) : Prop where
  checked : chain lo hi xs

-- Reuse independently checked blocks without assuming the boundaries meet.
theorem join {a b c : Nat} {xs ys : List (Nat × Nat)}
    (first : Block a b xs) (second : Block b c ys) : Block a c (xs ++ ys) := by
  obtain ⟨x⟩ := first
  obtain ⟨y⟩ := second
  constructor
  induction xs generalizing a with
  | nil =>
    simp only [chain,beq_iff_eq] at x
    subst a
    exact y
  | cons p ps ih =>
    obtain ⟨lo,hi⟩ := p
    simp only [chain,Bool.and_eq_true,List.cons_append] at x ⊢
    exact ⟨x.1,ih x.2⟩

theorem complete (n : Nat) {xs : List (Nat × Nat)} (h : Block 0 n xs) :
    ∀ i, (xs.filter (covers i)).length = if i < n then 1 else 0 := by
  simpa using (partition 0 n xs h.checked).2

end ThorWorkspace
