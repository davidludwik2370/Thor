import P3Access

namespace Production.Standard.Calls.Access
open PartC
set_option autoImplicit false

-- Finite paths in an arbitrary finite graph, including recursive
-- components. A cycle on its own is not a reason for writable access.
inductive Requires (g : Graph) : Key → List Site → Prop
  | direct {k p} : ⟨k,p,none⟩ ∈ g → Requires g k [p]
  | via {k p t ps} : ⟨k,p,some t⟩ ∈ g → Requires g t ps → Requires g k (p::ps)

def Realized (g : Graph) (why : Reasons) : Prop :=
  ∀ k ps, (k,ps) ∈ why → Requires g k ps

variable {g : Graph} {why : Reasons} {k : Key} {ps : List Site}

theorem Realized.hit (h : Realized g why) (hit : why.lookup k = some ps) :
    Requires g k ps := by
  obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  apply h
  rw [eq]
  simp

theorem nextMember : (k,ps) ∈ infer g why ↔
    ∃ d ∈ g, why.lookup d.source = none ∧ d.path why = some ps ∧ d.source = k := by
  simp only [infer,List.mem_filterMap]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  cases why.lookup d.source <;> cases d.path why <;> simp [guard,and_comm] <;> try exact nofun

theorem Realized.next (h : Realized g why) : Realized g (infer g why) := by
  intro a sites mem
  obtain ⟨⟨b,p,opt⟩,edge,_,path,rfl⟩ := nextMember.mp mem
  cases opt with
  | none =>
    simp [Need.path] at path
    subst sites
    exact .direct edge
  | some target =>
    simp [Need.path] at path
    obtain ⟨tail,found,rfl⟩ := path
    exact .via edge (h.hit found)

theorem Realized.after (h : Realized g why) (rounds : Nat) :
    Realized g (grow g rounds why) := by
  induction rounds generalizing why with
  | zero => exact h
  | succ n ih =>
    rw [grow]
    split
    · exact h
    · rename_i eq
      apply ih
      rw [← eq]
      intro a sites mem
      exact (List.mem_append.mp mem).elim (h a sites) (h.next a sites)

def pending (g : Graph) (why : Reasons) : Graph :=
  g.filter fun d => (why.lookup d.source).isNone

-- At least one previously absent source is accounted for at each
-- nonempty round. Count edges, so duplicate formal names do not need
-- a separate deduplication argument.
theorem decrease {m : Key} {path : List Site} {rest : Reasons}
    (work : infer g why = (m,path)::rest) :
    (pending g (why ++ (m,path)::rest)).length < (pending g why).length := by
  have mem : (m,path) ∈ infer g why := by rw [work]; simp
  obtain ⟨d,edge,missing,_,rfl⟩ := nextMember.mp mem
  have double : pending g (why ++ (d.source,path)::rest) =
      (pending g why).filter fun x => (((d.source,path)::rest).lookup x.source).isNone := by
    unfold pending
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    rw [List.lookup_append]
    cases why.lookup x.source <;> simp [Option.or]
  rw [double]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨d,List.mem_filter.mpr ⟨edge,by simp [missing]⟩,by simp⟩

theorem stationary (n : Nat) (bound : (pending g why).length ≤ n) :
    infer g (grow g n why) = [] := by
  induction n generalizing why with
  | zero =>
    rw [grow]
    cases e : infer g why with
    | nil => rfl
    | cons pair rest =>
      obtain ⟨m,path⟩ := pair
      have h := decrease e
      omega
  | succ n ih =>
    rw [grow]
    split
    · assumption
    · rename_i pair rest e
      obtain ⟨m,path⟩ := pair
      have h := decrease e
      apply ih
      omega

theorem solved (graph : Graph) : solve graph = some (grow graph graph.length []) := by
  have bound : (pending graph []).length ≤ graph.length := List.length_filter_le _ _
  simp [solve,stationary _ bound,guard]

theorem Requires.found (req : Requires g k ps) (complete : infer g why = []) :
    ∃ trace, why.lookup k = some trace := by
  have use : ∀ d ∈ g, ∀ tail, d.path why = some tail → ∃ t, why.lookup d.source = some t := by
    intro d member tail path
    cases h : why.lookup d.source with
    | some t => exact ⟨t,rfl⟩
    | none =>
      have mem := nextMember.mpr ⟨d,member,h,path,rfl⟩
      rw [complete] at mem
      contradiction
  induction req with
  | direct edge => exact use _ edge _ rfl
  | @via _ p _ _ edge _ ih =>
    obtain ⟨trace,hit⟩ := ih
    apply use _ edge (p :: trace)
    simp [Need.path,hit]

theorem exactRequirements (graph : Graph) :
    ∃ table, solve graph = some table ∧ Realized graph table ∧
      ∀ a, (∃ path, table.lookup a = some path) ↔ ∃ path, Requires graph a path := by
  have h : Realized graph [] := by simp [Realized]
  have bound : (pending graph []).length ≤ graph.length := List.length_filter_le _ _
  refine ⟨_,solved graph,h.after _,fun a => ⟨?_,?_⟩⟩
  · rintro ⟨p,hit⟩
    exact ⟨p,(h.after _).hit hit⟩
  · rintro ⟨p,req⟩
    exact req.found (stationary _ bound)

end Production.Standard.Calls.Access
