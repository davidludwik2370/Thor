import P3Projection

/- The weak launch relation records when a retry was permitted. To
   establish byte preservation we use the actual sender step, which
   also checks the proposed edits before advancing to the next job. -/
namespace Production.Publication.Resources
open PartC Delivery
set_option autoImplicit false
set_option maxHeartbeats 1800000

def Carries (k : String) (bs : ThorInput.Bytes) (b : Bundle) :=
  ((b.files ++ b.resources).map Prod.fst).Nodup ∧ (k,bs) ∈ b.resources

def Reads (k : String) (bs : ThorInput.Bytes) (files : Tree) :=
  Surface.contents files (.file "" k) = some (.data bs)

def Log (k : String) (bs : ThorInput.Bytes) (xs : List Invocation) :=
  ∀ row ∈ xs, Reads k bs row.2

def Holds (k : String) (bs : ThorInput.Bytes) : Cursor → Prop
  | .files b => Carries k bs b
  | .command j | .retrying j _ => Carries k bs j.bundle ∧ Log k bs j.past

variable {k : String} {bs : ThorInput.Bytes}

theorem Carries.read {b} (has : Carries k bs b) : Reads k bs (b.files ++ b.resources) :=
  readBack has.1 (List.mem_append_right _ has.2)

theorem Carries.edits {b c} (has : Carries k bs b) (ok : editable b c) :
    Carries k bs c := by
  unfold Carries
  rw [List.map_append,ok.2.2.1,ok.2.2.2,← List.map_append]
  exact has

theorem logged {j : Delivery.Job} (has : Carries k bs j.bundle) (past : Log k bs j.past) :
    Log k bs j.launched := by
  intro row mem
  rcases List.mem_append.mp mem with earlier|now
  · exact past _ earlier
  · cases List.mem_singleton.mp now
    exact has.read

theorem throughSender {api a t} (q : (sender api).State)
    (done : Runs (sender api) a q (.done t)) (inv : Holds k bs q) :
    Reads k bs t.files ∧ Log k bs t.launches := by
  generalize answer : Answer.done t = final at done
  induction done with
  | @halt q y stop =>
    subst y
    change Cursor at q
    cases q with
    | files b =>
      change start api a b = _ at stop
      change Carries k bs b at inv
      simp only [start] at stop
      split at stop
      · cases stop
        exact ⟨inv.read,fun _ h => by cases h⟩
      · contradiction
    | command => contradiction
    | retrying j reply =>
      change react j _ reply = _ at stop
      cases reply <;> simp only [react] at stop
      · cases stop
        exact ⟨inv.1.read,logged inv.1 inv.2⟩
      all_goals (repeat first | split at stop | cases stop)
  | @next q next y step _ ih =>
    refine ih ?_ answer
    change Cursor at q next
    cases q with
    | files b =>
      change start api a b = .next next at step
      simp only [start] at step
      split at step
      · contradiction
      · cases step; exact ⟨inv,fun _ h => by cases h⟩
    | command j =>
      change Move.next (Cursor.retrying j (api.run a j.index j.command j.bundle)) =
        .next next at step
      cases step
      exact inv
    | retrying j reply =>
      change react j _ reply = .next next at step
      cases reply <;> simp only [react] at step <;> try contradiction
      · split at step
        · cases step; exact ⟨inv.1,logged inv.1 inv.2⟩
        · contradiction
      · split at step
        · cases step; exact ⟨inv.1,logged inv.1 inv.2⟩
        · contradiction
      · split at step
        · split at step
          · rename_i allowed
            cases step
            exact ⟨inv.1.edits allowed,logged inv.1 inv.2⟩
          · contradiction
        · contradiction

-- With a physical read on the left, the claim includes every revision
-- ever handed to Odin, not just the last accepted one.
theorem onDisk {api a l b t}
    (ok : execute (emitter assets) a l = .done b)
    (sent : execute (sender api) a b = .done t)
    (member : (k,bs) ∈ b.resources) :
    (∃ dir leaf, a.platform.resources (.file dir leaf) = some (.data bs) ∧
      (.binding k,ThorShipReads.Value.resolved (Origins.key dir leaf)) ∈ l.dependencies) ∧
    Reads k bs t.files ∧ Log k bs t.launches := by
  exact ⟨(provided ok member).1,throughSender _ (ran sent)
    (show Carries k bs b from ⟨(noCollision (emitted ok).1).1,member⟩)⟩

end Production.Publication.Resources
