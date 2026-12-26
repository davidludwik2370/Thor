import P3RowRoute

/- The initial choice represents a whole feasible history. After that
   one silent transition, the cursor fixes every successor. A witness
   on just the first history would miss the allocation-failure branch. -/
namespace Production.Standard.Contracts.Rows.Caller
open PartC
set_option autoImplicit false

variable {scripts : List (List Op)} {e : Entry}

def beginCode (code : List Op) : Cursor := {todo := code}

def beginState (scripts : List (List Op)) (e : Entry) (code : List Op) :
    Flow.Config (machine scripts e) :=
  (⟨Literal.initial,1⟩,State.running (beginCode code))

theorem stays {h : Heap} {instr : Flow.Instruction Cursor}
    {a : Flow.Move (machine scripts e)}
    (hit : Flow.perform (machine scripts e) h (embed instr) = .inr a) :
    ∃ s, a.after.2 = State.running s := by
  cases instr <;> simp only [embed,Flow.perform,Sum.inr.injEq] at hit <;>
    first | contradiction | (subst a; exact ⟨_,rfl⟩)

theorem chosen {α : Type} (x : α) (xs : List α) (i : Nat) :
    ((x::xs)[i]?.getD x) ∈ (x::xs) := by
  cases eq : (x::xs)[i]? with
  | none => exact .head _
  | some a => exact List.mem_of_getElem? eq

def completed (q : Flow.Config (machine scripts e)) :=
  (∃ s, q.2 = State.running s) ∧
  ∃ n a, Flow.finish (m := machine scripts e) n q = some a

-- Local completion also works on an abstract external buffer. Vet
-- instantiates this with physical bytes only.
def inputs (d : Flow.Machine) (valid : ThorInput.Bytes → Prop) (q : Flow.Config d) :=
  ∃ args stdin, valid stdin ∧ Flow.enter d (Flow.initial args stdin) = some q

theorem allFrom (valid : ThorInput.Bytes → Prop) (empty : valid []) (nonempty : scripts ≠ [])
    (checked : ∀ code ∈ scripts, ∃ n a, Flow.finish (m := machine scripts e) n
      (beginState scripts e code) = some a) :
    Vetting.Safe (Flow.fromStarts (machine scripts e) (inputs (machine scripts e) valid)) := by
  cases scripts with
  | nil => contradiction
  | cons x xs =>
    let m := machine (x::xs) e
    apply Vetting.byInvariant (inv := fun q =>
      inputs m valid q ∨ completed (scripts := x::xs) (e := e) q)
    refine ⟨⟨_,[],[],empty,rfl⟩,fun _ entry => .inl entry,?_⟩
    rintro q (entry | certified) site op r ⟨edge,⟨i,tried⟩,rfl,rfl,rfl⟩
    · obtain ⟨args,stdin,_,eq⟩ := entry
      change some ((⟨{Literal.initial with external := stdin},1⟩,
        State.start ((x::xs).map beginCode)) : Flow.Config m) = some q at eq
      cases eq
      let c := ((x::xs).map beginCode)[i]?.getD (beginCode x)
      have mem : c ∈ (x::xs).map beginCode := chosen (beginCode x) (xs.map beginCode) i
      obtain ⟨code,inside,matchCode⟩ := List.mem_map.mp mem
      obtain ⟨n,ans,ok⟩ := checked code inside
      change Sum.inr (⟨none,none,none,⟨{Literal.initial with external := stdin},1⟩,
        State.running c⟩ : Flow.Move m) = Sum.inr edge at tried
      cases tried
      refine ⟨by intro a falseEq; contradiction, .inr ⟨⟨_,rfl⟩,n,Flow.adjust stdin ans,?_⟩⟩
      rw [← matchCode]
      exact (Flow.changeInput (m := m) stdin n (beginState (x::xs) e code)).trans
        (by rw [ok]; rfl)
    · change Flow.Config m at q
      obtain ⟨⟨s,ctrl⟩,n,ans,hit⟩ := certified
      change Flow.perform m q.1 (m.next q.2 i) = .inr edge at tried
      rw [ctrl] at tried
      have follow := stays (scripts := x::xs) (e := e) (h := q.1) (instr := step s) tried
      have same : Flow.first (m := m) q = .inr edge := by
        unfold Flow.first
        rw [ctrl]
        exact tried
      cases n with
      | zero => contradiction
      | succ n =>
        rw [Flow.finish,same] at hit
        simp only at hit
        split at hit
        · rename_i ok
          obtain ⟨a,rest,_⟩ := Option.map_eq_some_iff.mp hit
          exact ⟨Flow.passesIff.mp ok,.inr ⟨follow,n,a,rest⟩⟩
        · contradiction

theorem allPaths (nonempty : scripts ≠ [])
    (checked : ∀ code ∈ scripts, ∃ n a, Flow.finish (m := machine scripts e) n
      (beginState scripts e code) = some a) :
    Vetting.Safe (Flow.memory (machine scripts e)) :=
  allFrom Scope.bytes Flow.emptyInput nonempty checked

end Production.Standard.Contracts.Rows.Caller
