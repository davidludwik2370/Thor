import P3StationHistory

/- Cut at the nth launch, rather than searching for the command by
   value. Two retries can use identical arguments on different bytes. -/
namespace Production.Standard.Provision.Process.Driver
open PartC Native
open ThorShipCall (Call)
set_option autoImplicit false

variable {i : Nat} {c : Call} {files : Tree} {before after : Native.Record}
    {cpu : Processor} {p q : cpu.State}

theorem appended {op} (hit : (observe before op).launches[i]? = some (c,files)) :
    before.launches[i]? = some (c,files) ∨
      op = some (.invoke c) ∧ i = before.launches.length ∧
        before.selected.map Prod.fst = some files := by
  cases op with
  | none => exact .inl hit
  | some op =>
    cases op <;> try exact .inl hit
    rename_i call
    unfold observe record at hit
    cases picked : before.selected with
    | none => rw [picked] at hit; exact .inl hit
    | some pair =>
      obtain ⟨tree,flags,locations⟩ := pair
      rw [picked] at hit
      change (before.launches ++ [(call,tree)])[i]? = some (c,files) at hit
      by_cases old : i < before.launches.length
      · exact .inl (by rwa [List.getElem?_append_left old] at hit)
      · have lt := List.getElem?_eq_some_iff.mp hit
        have bound := lt.choose
        simp only [List.length_append,List.length_cons,List.length_nil] at bound
        have eq : i = before.launches.length := by omega
        simp [eq] at hit
        exact .inr ⟨by rw [hit.1],eq,by simp [hit.2]⟩

theorem nthCut (path : Prefix cpu p before q after)
    (hit : after.launches[i]? = some (c,files)) :
    before.launches[i]? = some (c,files) ∨
      ∃ u v middle, Prefix cpu p before u middle ∧
        cpu.step u = .next (some (.invoke c)) v ∧
        i = middle.launches.length ∧ middle.selected.map Prod.fst = some files ∧
        Prefix cpu v (record middle (.invoke c)) q after := by
  induction path with
  | here => exact .inl hit
  | query tick _ ih =>
    rcases ih hit with old | ⟨u,v,middle,left,here,rest⟩
    · exact .inl old
    exact .inr ⟨_,_,_,.query tick left,here,rest⟩
  | step tick tail ih =>
    rcases ih hit with old | ⟨u,v,middle,left,here,rest⟩
    · rcases appended old with prior | ⟨rfl,idx,sel⟩
      · exact .inl prior
      exact .inr ⟨_,_,_,.here _ _,tick,idx,sel,tail⟩
    exact .inr ⟨_,_,_,.step tick left,here,rest⟩

theorem dispatch {k : Kernel} {first last : Cursor k}
    (tick : k.instruction first = .next (some (.invoke c)) last) :
    ∃ q u next, first = .running q u ∧ last = .running next u ∧
      k.step q = .advance (some (.invoke c)) next := by
  cases first with
  | waiting => contradiction
  | running q u =>
    change project u (k.step q) = _ at tick
    cases eq : k.step q <;> rw [eq] at tick <;> simp only [project] at tick <;> try contradiction
    · rename_i op next
      cases op with
      | none => cases tick
      | some a =>
        cases a <;> cases tick
        exact ⟨_,_,_,rfl,rfl,eq⟩
    · rename_i m next
      cases h : account u m with
      | none => rw [h] at tick; cases tick
      | some pair =>
        obtain ⟨_,v⟩ := pair
        rw [h] at tick
        cases v <;> cases tick
    · split at tick <;> cases tick
    · split at tick <;> cases tick

theorem consumed {op next code out} (path : Prefix cpu p before q after)
    (stop : cpu.step q = .exit code out) (tick : cpu.step p = .next op next) :
    Prefix cpu next (observe before op) q after := by
  cases path with
  | here => rw [stop] at tick; cases tick
  | query head => rw [head] at tick; cases tick
  | step head tail => rw [head] at tick; cases tick; exact tail

end Production.Standard.Provision.Process.Driver
