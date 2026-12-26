import ThorC15Scope
import ThorC15Bind

/- Two vectors in namescope.rs versus one table in the model. A failed
   index access in the interpreter is never silently mapped to file scope.
   The other effects of the indexing loop are outside this projection. -/
namespace ThorC15Index
open ThorC15Scope ThorFrontFrames ThorIndexFrontend
set_option maxRecDepth 68000
set_option maxHeartbeats 12000000

def implementation : String := include_str "../rust/src/namescope.rs"

-- Match the actual local declarations, loop header, updates, publication
-- and iterator. Keep the array selectors explicit, so accidentally swapping
-- heads and parents in a read or a write changes the decoded program.
inductive Vec where
  | heads | parents
  deriving DecidableEq

abbrev Code := Vec × Vec × Vec
def region (ls : List String) (header : String) (n : Nat) :=
  ((ls.dropWhile (· != header)).take n)

def read (s : String) : Option Code := do
  let ls := ThorC15Read.lines s
  let [_, "            let mut parents = Vec::with_capacity(source.nodes.len());"] :=
    region ls "            let mut heads: Vec<NodeId> = Vec::with_capacity(source.nodes.len());" 2 | none
  let [_, "                let id = NodeId(n);",
    "                if matches!(node.kind.as_str(), \"ProcedureType\" | \"StructType\" | \"UnionType\") {",
    "                    self.signatures.insert(Ref { file, node: id }, std::sync::OnceLock::new());",
    "                }",src,
    "                heads.push(if is_scope(source, id) { id } else { parent });",
    "                parents.push(parent);"] :=
    region ls "            for (n, node) in source.nodes.iter().enumerate() {" 8 | none
  let [_, "            self.parents.push(parents);"] := region ls "            self.heads.push(heads);" 2 | none
  let [_,"        std::iter::successors(",first,step,"        )","    }"] :=
    region ls "    pub fn scopes(&self, reference: Ref) -> impl Iterator<Item = NodeId> + '_ {" 6 | none
  let vector := fun (x : String) => match x with
    | "heads" => some Vec.heads | "parents" => some Vec.parents | _ => none
  return (← vector (← ThorC15Read.strip "                let parent = node.parent.map(|p| " "[p.0]).unwrap_or(NodeId(0));" src),
    ← vector (← ThorC15Read.strip "            Some(self." "[reference.file][reference.node.0])," first),
    ← vector (← ThorC15Read.strip "            move |id| (id.0 != 0).then(|| self." "[reference.file][id.0])," step))

def program : Code := (.heads,.heads,.parents)
theorem decoded : read implementation = some program := by decide +kernel

abbrev Arrays := List Nat × List Nat
def get (a : Arrays) : Vec → List Nat
  | .heads => a.1
  | .parents => a.2

def arrays (a : Table) : Arrays := (a.map Entry.head,a.map Entry.outer)

def parentAt (a : Arrays) (v : Vec) : Option Nat → Option Nat
  | none => some 0
  | some j => (get a v)[j]?

def fill (p : Program) (code : Code) (w : Wire) : Nat → Option Arrays
  | 0 => some ([],[])
  | i+1 => do
    let a ← fill p code w i
    let node ← w[i]?
    let outer ← parentAt a code.1 node.parent
    return (a.1 ++ [if scope p w i then i else outer],a.2 ++ [outer])

theorem root {src w} (valid : ThorFrontResolve.valid src w) :
    tag w 0 = "File" ∧ parent w 0 = none := by
  simp only [ThorFrontResolve.valid,Bool.and_eq_true] at valid
  have len : 0 < w.length := by cases w <;> simp_all
  have h := List.all_eq_true.mp valid.2 0 (List.mem_range.mpr len)
  cases row : w[0]? with
  | none => simp [row] at h
  | some r =>
    cases up : r.parent with
    | none => simp [row,up] at h; simp [tag,parent,row,up,h.2]
    | some => simp [row,up] at h

theorem vectors {src w} (valid : ThorFrontResolve.valid src w) (n) (hn : n ≤ w.length) :
    fill code program w n = some (arrays (build w n)) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have hi : i < w.length := hn
    have row := List.getElem?_eq_getElem hi
    have test := scopeAt (root valid).1 (root valid).2 i
    have ord := ThorFrontResolve.ordered valid
    have access : parentAt (arrays (build w i)) program.1 w[i].parent =
        some (headAt (build w i) (upId w i)) := by
      cases par : w[i].parent with
      | none =>
        have eq : i = 0 := by
          simp only [ThorFrontResolve.valid,Bool.and_eq_true] at valid
          have ok := List.all_eq_true.mp valid.2 i (List.mem_range.mpr hi)
          simp [row,par] at ok
          exact ok.2.1
        subst i
        rfl
      | some j =>
        have earlier : j < i := ord i j (by simp [ThorFrontRoles.Parent,row,par])
        have mem : j < (build w i).length := by simpa [size] using earlier
        simp [parentAt,get,program,arrays,headAt,upId,row,par,List.getElem?_eq_getElem mem]
    simp only [fill,ih (by omega),row,bind,Option.bind_some,access,test]
    simp only [build,entry,arrays,
      List.map_append,List.map_cons,List.map_nil,pure]

def successors (a : Arrays) (v : Vec) : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | _+1, 0 => some [0]
  | f+1, i+1 => do
    let j ← (get a v)[i+1]?
    return (i+1) :: (← successors a v f j)

def scopes (args : Code) (p : Program) (w : Wire) (i : Nat) : Option (List Nat) := do
  let a ← fill p args w w.length
  let j ← (get a args.2.1)[i]?
  successors a args.2.2 w.length j

open ThorFrontRoles in
theorem bound {w} (order : Ordered w) {i n} (hi : i < n) :
    headAt (build w n) i ≤ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases zero : i = 0
    · subst i
      simp [headAt,built _ hi,entry,build]
    have pos : 0 < i := Nat.pos_of_ne_zero zero
    have lt := smaller order pos
    have par := ih _ lt (Nat.lt_trans lt hi)
    change ((build w n)[i]?.map Entry.head).getD 0 ≤ _
    rw [exactEntry order pos hi]
    simp [entry]
    split <;> omega

theorem iteration {w} (ord : ThorFrontRoles.Ordered w) {i n fuel} (hi : i < n)
    (enough : i < fuel) :
    successors (arrays (build w n)) .parents fuel i = some (walk (build w n) fuel i) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have pos : 0 < i+1 := by omega
      have lt := smaller ord pos
      have le := bound ord (Nat.lt_trans lt hi)
      have next := ih (by omega : headAt (build w n) (upId w (i+1)) < n) (by omega)
      simp [successors,arrays,get,walk,outerAt,exactEntry ord pos hi,entry] at next ⊢
      rw [next]; rfl

theorem iterate {src w i} (valid : ThorFrontResolve.valid src w) (hi : i < w.length) :
    (read implementation).bind (fun args =>
      (ThorC15Scope.read source).bind fun p => scopes args p w i) =
        some (lexical w w.length i) := by
  have ord := ThorFrontResolve.ordered valid
  have lt := Nat.lt_of_le_of_lt (bound ord hi) hi
  have run := iteration ord lt lt
  rw [compressed ord hi hi hi] at run
  have mem : i < (build w w.length).length := by simpa [size] using hi
  simp only [decoded,ThorC15Scope.decoded,Option.bind_some,scopes,vectors valid _ (Nat.le_refl _)]
  simpa [get,arrays,program,headAt,List.getElem?_eq_getElem mem] using run

end ThorC15Index
