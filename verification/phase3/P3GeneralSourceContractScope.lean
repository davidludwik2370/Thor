import P3GeneralSourceObligations
import P3GeneralSourceActions

/- A source definition determines runtime behavior. A Thor ownership
   promise also needs proof for the calls used to establish it. Apply
   this distinction both to project companions and to SDK bodies. -/
namespace Production.Standard.General.Source.Raw.Check.Ownership
open PartC (Callee)
set_option autoImplicit false
variable {s : Universe} {cmd : Argv.Command}

structure Scope where
  -- Each caller of one of these signatures needs checking.
  exposed : List Callee
  -- Each of these bodies, including its callees, needs evidence.
  bodies : List Callee

def roots (ms : Members s cmd) :=
  ms.flatMap fun m => if m.tags.contract.isEmpty then [] else m.keys

def plain (t : Ground) :=
  (Actions.flat t).any (· != .slice)

def crosses (r : Body.Routine s cmd) :=
  let h := r.proc.head
  h.inputs.any (fun p => !plain p.param.type) || h.outputs.any (fun p => !plain p.type)

-- A wrapper with only plain inputs and outputs is checked itself but
-- does not pass the ownership obligation on to its own callers.
def expand (rs : Body.Rows s cmd) (b : Scope) : Scope :=
  let callers := rs.filter fun r => r.calls.any b.exposed.contains
  let required := rs.filter fun r => b.bodies.contains r.key
  ⟨(b.exposed ++ (callers.filter crosses).map Body.Routine.key).eraseDups,
    (b.bodies ++ callers.map Body.Routine.key ++ required.flatMap Body.Routine.calls).eraseDups⟩

def obligations (ms : Members s cmd) :=
  let rs := allRows ms
  let start := roots ms
  -- At most two new memberships per instance. Check closure separately.
  (rs ++ rs).foldl (fun b _ => expand rs b) (Scope.mk start start)

def supported (ms : Members s cmd) :=
  let b := obligations ms
  let next := expand (allRows ms) b
  next.exposed.all b.exposed.contains && next.bodies.all b.bodies.contains &&
    b.bodies.all (fun k => ThorFrontParse.thorMode k.1.1 false)

theorem thorBody {ms : Members s cmd} (ok : supported ms) {k}
    (need : k ∈ (obligations ms).bodies) : ThorFrontParse.thorMode k.1.1 false :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 k need

theorem helper {ms : Members s cmd} (ok : supported ms) {r : Body.Routine s cmd}
    (row : r ∈ allRows ms) (need : r.key ∈ (obligations ms).bodies)
    {k} (call : k ∈ r.calls) : k ∈ (obligations ms).bodies := by
  apply List.contains_iff_mem.mp
  apply List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  simp only [expand,List.mem_eraseDups,List.mem_append]
  exact .inr (List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨row,List.contains_iff_mem.mpr need⟩,call⟩)

theorem caller {ms : Members s cmd} (ok : supported ms) {r : Body.Routine s cmd}
    (row : r ∈ allRows ms) {k} (call : k ∈ r.calls) (known : k ∈ (obligations ms).exposed) :
    r.key ∈ (obligations ms).bodies ∧ (crosses r → r.key ∈ (obligations ms).exposed) := by
  have hit : r ∈ (allRows ms).filter (fun t => t.calls.any (obligations ms).exposed.contains) :=
    List.mem_filter.mpr ⟨row,List.any_eq_true.mpr ⟨k,call,List.contains_iff_mem.mpr known⟩⟩
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  constructor
  · apply List.contains_iff_mem.mp
    apply List.all_eq_true.mp right
    simp only [expand,List.mem_eraseDups,List.mem_append]
    exact .inl (.inr (List.mem_map_of_mem hit))
  · intro passes
    apply List.contains_iff_mem.mp
    apply List.all_eq_true.mp left
    simp only [expand,List.mem_eraseDups,List.mem_append]
    exact .inr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hit,passes⟩))

theorem promised {ms : Members s cmd} {k} (written : k ∈ roots ms) :
    k ∈ (obligations ms).exposed ∧ k ∈ (obligations ms).bodies := by
  suffices ∀ rs : Body.Rows s cmd, ∀ b : Scope, k ∈ b.exposed → k ∈ b.bodies →
      let out := rs.foldl (fun x _ => expand (allRows ms) x) b
      k ∈ out.exposed ∧ k ∈ out.bodies from
    this _ ⟨roots ms,roots ms⟩ written written
  intro rs
  induction rs with
  | nil => exact fun _ x y => ⟨x,y⟩
  | cons _ _ ih =>
    intro b x y
    exact ih (expand (allRows ms) b)
      (by simp [expand,x]) (by simp [expand,y])


end Production.Standard.General.Source.Raw.Check.Ownership
