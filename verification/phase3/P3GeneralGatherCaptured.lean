import P3GeneralGatherBacking

/- Instantiate the general visit relation for *every* already captured
   series of spreads. Input occurrences are in the actual iterator's
   chosen order. This proves realizability of the logical fold in the
   shared command model without any assumption about a Rust reader.
   This projection has no allocator, so it makes no claim about the
   lifetime of a runtime construction buffer. -/
namespace Production.Standard.General.Gather.Captured
open PartC Control
set_option autoImplicit false
variable {c : Columns}

inductive Packet (c : Columns) where
  | rows (xs : List (Row c))
  | flag (b : Bool)

def decode : Packet c → Option (List (Row c))
  | .rows xs => some xs
  | _ => none

def builder (dst : Target c) (test : Compare dst) : Iteration.Builder (Packet c) where
  test args := match args with
    | [.flag b] => b
    | _ => false
  insert buf pack := match buf,pack with
    | .rows xs,[.rows chunk] =>
      values [.rows (emit dst test xs (chunk.map (copied c))),.flag true]
    | _,_ => Choice.bad
  complete buf := values [buf,.flag true]
  release _ := Control.skip

def view (dst : Target c) (src : Origin c) (test : Compare dst) : View (Packet c) dst :=
  ⟨⟨fun _ _ => none,fun _ => decode⟩,some src,fun _ => test⟩

-- Capture only an accepted batch. A false filter has no output term
-- to evaluate, so even an erroneous producer cannot contribute.
def row (chunk : Option (List (Row c))) : Iteration.Row (Packet c) where
  fetch := values []
  filter _ := some (values [.flag chunk.isSome])
  produce _ := match chunk with
    | none => Choice.bad
    | some xs => values [.rows xs]

def admissible (dst : Target c) (src : Origin c) (steps : List (Option (List (Row c)))) :=
  accepts dst src ∧ ∀ xs, some xs ∈ steps → extent xs.length src

def entries (steps : List (Option (List (Row c)))) :=
  (steps.filterMap id).flatten.map (copied c)

variable {dst : Target c} {src : Origin c} {test : Compare dst}

theorem observes (h xs) :
    Holds (view dst src test).repr dst h (.rows xs) xs := by
  refine ⟨xs,rfl,?_⟩
  unfold represents
  split <;> first | exact List.Perm.refl _ | exact rfl

theorem witness {steps} (ok : admissible dst src steps)
    (p : Project (Packet c)) (h n init) (comparison : Compare dst) :
    let final := emit dst comparison init (entries steps)
    Visits p (builder dst comparison) (view dst src comparison) (steps.map row)
      h n (.rows init) init [] (.rows final) final h n := by
  induction steps generalizing init with
  | nil =>
    apply Visits.done (ok := .flag true)
    · exact observes _ _
    · exact finish _ _ _
    · rfl
    · exact observes _ _
  | cons item rest ih =>
    have next : admissible dst src rest :=
      ⟨ok.1,fun xs hx => ok.2 xs (List.mem_cons_of_mem _ hx)⟩
    cases item with
    | none =>
      exact Visits.skip (row := row (c := c) none) (input := []) (test := values [.flag false]) (finish _ _ _) rfl
        (finish _ _ _) rfl (ih next init)
    | some xs =>
      have batch : Spreads dst src xs (xs.map (copied c)) := by
        refine ⟨ok.1,ok.2 _ List.mem_cons_self,xs,?_,rfl⟩
        unfold order
        split <;> first | exact List.Perm.refl _ | exact rfl
      have eq : entries (some xs :: rest) = xs.map (copied c) ++ entries rest := by
        simp [entries]
      dsimp only
      rw [eq,batches]
      let ys := emit dst comparison init (xs.map (copied c))
      exact Visits.take (row := row (some xs)) (finish _ _ _)
        (Keep.pass (flags := [.flag true]) (finish _ _ _) rfl)
        (finish _ _ _) (Contribution.spread (contents := xs) rfl batch) (observes _ _)
        (more := .rows ys) (ok := .flag true) (finish _ _ _) rfl (observes _ _) (ih next ys)

theorem construct {steps} (ok : admissible dst src steps)
    (p : Project (Packet c)) (h n) (comparison : Compare dst) (site : Site) :
    Runs p (construction (builder dst comparison) site (values [])
      (fun _ => steps.map row) (.rows [])) h n []
      (.normal [.rows (emit dst comparison [] (entries steps))]) h n :=
  (fromSource site (fun _ => steps.map row) (finish _ _ _)
    (observes _ _) (witness ok p h n [] comparison)).1

theorem constantExtent {t : Layout} (steps : List (Option (List (Row (.single t)))))
    (comparison : Compare (Target.constant (t := t))) :
    let result := emit (.constant : Target (.single t)) comparison [] (entries steps)
    output result.length (Target.constant (t := t)) =
      Ground.fixed ((steps.filterMap id).flatten.length) t.source := by
  dsimp only
  rw [sequence _ _ _ _ rfl,List.nil_append,List.length_map]
  unfold entries
  rw [List.length_map]
  rfl

end Production.Standard.General.Gather.Captured
