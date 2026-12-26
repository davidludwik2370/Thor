import P3ChildAccount

namespace Production.Delivery.Child.Output
open PartC Routing
open ThorShipCall (Call)
set_option autoImplicit false

variable {s : Services} {a : Attempt} {n : Nat} {c : Call} {b next : Bundle} {cap : Capture}

-- No provider of tool settings, source positions or warning policy can
-- convert a located source error into a request for a single module.
theorem noRetry {j : Json} (member : j ∈ (document c cap).items.getD [])
    (source : (j.field "type").text = some "error")
    (file : ((j.field "pos").field "file").text.isSome) :
    (respond s a n c b cap).reply ≠ .collision := by
  intro bad
  have h := derived bad (by rfl)
  have unlocated := (Bool.and_eq_true_iff.mp h.2.2.2.2).1
  have located := (locatedItem _).mpr ⟨j,member,source,file⟩
  simp [Child.rows,located] at unlocated

private theorem each {rs : List Row} {ls : List Local} {idx : Index}
    (complete : rs.mapM (candidate b idx) = some ls) {row : Row} (member : row ∈ rs) :
    ∃ l ∈ ls, candidate b idx row = some l := by
  induction rs generalizing ls with
  | nil => contradiction
  | cons first more ih =>
    rw [List.mapM_cons] at complete
    obtain ⟨v,one,rest⟩ := Option.bind_eq_some_iff.mp complete
    obtain ⟨vs,many,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨v,List.mem_cons_self,one⟩
    · obtain ⟨y,hit,ok⟩ := ih many later
      exact ⟨y,List.mem_cons_of_mem _ hit,ok⟩

def Matching (b : Bundle) (idx : Index) (j : Json) (l : Local) : Prop :=
  ∃ file : String, ((j.field "pos").field "file").text = some file ∧
    ((j.field "pos").field "offset").index = some l.start ∧
    idx file l.start ((project j).messages.head?.getD "") = some l ∧ eligible b l ∧
    (((j.field "msgs").list.getD []).head?.bind Json.text) =
      some ("'" ++ l.name ++ "' declared but not used")

theorem matched {j : Json} {idx : Index} {l : Local}
    (hit : candidate b idx (project j) = some l) : Matching b idx j l := by
  simp only [candidate,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨file,src,off,pos,item,found,_,allowed,rfl⟩ := hit
  have h : unused (project j) item ∧ eligible b item := by
    simp only [guard, Bool.and_eq_true] at allowed
    split at allowed <;> first | assumption | contradiction
  have parts := Bool.and_eq_true_iff.mp h.1
  have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp parts.1).2
  rw [pos] at eq
  cases Option.some.inj eq
  refine ⟨file,src,pos,found,h.2,?_⟩
  have msg := beq_iff_eq.mp parts.2
  rw [headMessage] at msg
  cases head : ((j.field "msgs").list.getD []).head? <;> rw [head] at msg
  case none => contradiction
  case some first =>
    simp only [Option.map_some,Option.some.injEq] at msg
    change first.text = _
    cases hfirst : first.text with
    | some text => rw [hfirst] at msg; exact congrArg some msg
    | none =>
      rw [hfirst] at msg
      have hnil := congrArg String.toList msg
      simp at hnil

-- Connect the bytes in this attempt to the *actual* edited bundle. A
-- second unrelated error cannot be hidden by the first repairable one.
theorem everyEdit (applied : (respond s a n c b cap).reply = .edits next) :
    ∃ sites, fixFiles b (patches sites) = some next.files ∧
      next.origins = Remap.rebuild b (patches sites) ∧
      ∀ j ∈ (document c cap).items.getD [], (j.field "type").text = some "error" →
        ∃ l ∈ sites, Matching b (s.declarations a n b) j l := by
  have reason := derived applied (by rfl)
  obtain ⟨_,sites,all,changes,origins⟩ := stable reason.2.2.2.2
  refine ⟨sites,changes,origins,?_⟩
  intro j member error
  have entry : project j ∈ Child.rows c cap := List.mem_map_of_mem member
  have kind : (project j).kind == "error" := by simp [project,error]
  obtain ⟨l,used,hit⟩ := each all (List.mem_filter.mpr ⟨entry,kind⟩)
  exact ⟨l,used,matched hit⟩

end Production.Delivery.Child.Output
