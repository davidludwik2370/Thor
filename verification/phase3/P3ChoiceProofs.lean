import P3PackageSyntax

namespace Production.Standard.Choice
open PartC Calls
set_option autoImplicit false

-- The declarative rule names exactly the tests that must be known.
-- No fact about a later arm is a premise in the matching case.
def Selects (test : Rows → Option Bool) (fallback : Option Terms)
    (arms : List Arm) (body : Option Terms) : Prop :=
  (body = fallback ∧ ∀ a ∈ arms, test a.labels = some false) ∨
  ∃ before a after, arms = before ++ a::after ∧
    (∀ b ∈ before, test b.labels = some false) ∧ test a.labels = some true ∧ body = some a.body

theorem preceding {test : Rows → Option Bool} {fallback : Option Terms}
    (prior : List Arm) (arms : List Arm)
    (miss : ∀ a ∈ prior, test a.labels = some false) :
    search test fallback (prior ++ arms) = search test fallback arms := by
  induction prior with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append,search,miss a List.mem_cons_self]
    exact ih (fun b h => miss b (List.mem_cons_of_mem _ h))

theorem first {test : Rows → Option Bool} {fallback : Option Terms}
    (prior : List Arm) (a : Arm) (later : List Arm)
    (miss : ∀ b ∈ prior, test b.labels = some false)
    (win : test a.labels = some true) :
    search test fallback (prior ++ a::later) = some (some a.body) := by
  rw [preceding prior _ miss,search,win]

theorem unknown {test : Rows → Option Bool} {fallback : Option Terms}
    (prior : List Arm) (a : Arm) (later : List Arm)
    (miss : ∀ b ∈ prior, test b.labels = some false) (stop : test a.labels = none) :
    search test fallback (prior ++ a::later) = none := by
  rw [preceding prior _ miss,search,stop]

theorem meaning {test fallback arms chosen} :
    search test fallback arms = some chosen ↔ Selects test fallback arms chosen := by
  constructor
  · intro ok
    induction arms with
    | nil =>
      rw [search] at ok
      exact .inl ⟨(Option.some.inj ok).symm,by simp⟩
    | cons a more ih =>
      rw [search] at ok
      cases decision : test a.labels with
      | none => rw [decision] at ok; contradiction
      | some b =>
        rw [decision] at ok
        cases b with
        | true => exact .inr ⟨[],a,more,rfl,by simp,decision,(Option.some.inj ok).symm⟩
        | false =>
          rcases ih ok with ⟨eq,all⟩|⟨prior,x,later,rfl,miss,win,rfl⟩
          · exact .inl ⟨eq,by simp [decision]; exact all⟩
          · exact .inr ⟨a::prior,x,later,rfl,by simp [decision]; exact miss,win,rfl⟩
  · rintro (⟨eq,miss⟩|⟨prior,a,later,rfl,miss,win,rfl⟩)
    · simpa [eq,search] using preceding (fallback := fallback) arms [] miss
    · exact first prior a later miss win

-- In particular an arm with several labels short-circuits internally.
theorem comma {f key prior x}
    (miss : ∀ b ∈ prior, matchesOne f key b = some false)
    (hit : matchesOne f key x = some true) (suffix : Rows) :
    anyLabel f key (prior ++ x::suffix) = some true := by
  induction prior with
  | nil => simp [anyLabel,hit]
  | cons y ys ih =>
    simp [anyLabel,miss y List.mem_cons_self,ih (fun z h => miss z (List.mem_cons_of_mem _ h))]

theorem noGuess {f selector cs} (present : selector.isEmpty = false) (absent : f selector = none) :
    pick f selector cs = none := by simp [pick,present,absent]

theorem captured {f selector cs key} (present : selector.isEmpty = false)
    (known : f selector = some key) {body} :
    pick f selector cs = some body ↔
      Selects (anyLabel f (some key)) cs.otherwise cs.ordered body := by
  simp [pick,present,known,meaning]

theorem disjointIntervals {f previous xs next}
    (added : verifyLabel f previous xs = some next)
    (ok : previous.intervals.Pairwise (fun a b => disjoint a b = true)) :
    next.intervals.Pairwise (fun a b => disjoint a b = true) := by
  simp [verifyLabel,guard] at added
  repeat' split at added
  all_goals simp_all [Option.bind_eq_some_iff]
  all_goals subst next; simp [ok]
  all_goals exact And.right (by assumption : _ ∧ _)

theorem pairwise {f seen} {rows : Rows} {checked}
    (accepted : rows.foldlM (verifyLabel f) seen = some checked)
    (ok : seen.intervals.Pairwise (fun a b => disjoint a b = true)) :
    checked.intervals.Pairwise (fun a b => disjoint a b = true) := by
  induction rows generalizing seen with
  | nil => cases accepted; exact ok
  | cons x xs ih =>
    rw [List.foldlM_cons] at accepted
    obtain ⟨next,added,rest⟩ := Option.bind_eq_some_iff.mp accepted
    exact ih rest (disjointIntervals added ok)

theorem ranges {f cs checked} (ok : verifyLabels f cs = some checked) :
    checked.intervals.Pairwise (fun a b => disjoint a b = true) :=
  pairwise (rows := cs.ordered.flatMap Arm.labels) (seen := {}) ok (by simp)

theorem noWhen {depth count rows chosen}
    (selected : Packages.selectFile depth count rows = some chosen) :
    chosen.any Packages.isWhen = false := by
  induction count generalizing rows with
  | zero =>
    rw [Packages.selectFile] at selected
    split at selected
    · contradiction
    · rename_i clear
      cases selected
      simpa using clear
  | succ n ih =>
    rw [Packages.selectFile] at selected
    split at selected
    · rename_i clear
      cases selected
      simpa using clear
    · obtain ⟨_,_,remaining⟩ := Option.bind_eq_some_iff.mp selected
      exact ih remaining

end Production.Standard.Choice
