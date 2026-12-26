import ThorFamilyLookup
import ThorFamilyReader

/- Decompose registration over contiguous preorder intervals. The
   registered binding always includes both the declaration and name id. -/
namespace ThorFamilyRegistry
open ThorIndexFrontend
open ThorFrontFrames
open ThorFrontResolve
open ThorFamilyRoles
open ThorScalar (File Bytes Step admissible well)
open ThorFamilyRows (header body)
open ThorFamilyLex (pivot)
open ThorFamilyBody (close)
open ThorFamilyWords (token)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def o (lib : Bool) : Nat := if lib then 5 else 3
def input (lib f) := (ThorFamilyWire.packet lib f).input
def wire (lib f) := rows (input lib f)
def label (x : Bytes) := ThorFrontParse.txt (token x 0)
theorem width {x} (h : ThorScalar.name x) : 0 < x.length := by
  cases x with
  | nil => contradiction
  | cons => exact Nat.zero_lt_succ _

theorem real {x} (h : ThorScalar.name x) :
    (label x).isEmpty = false ∧ label x ≠ "_" ∧ label x ≠ "int" ∧ label x ≠ "main" := by
  have a (v : String) := ThorFamilyWords.excluded (x:=v) (s:=x) (by simp [ThorFamilyWords.ordinary,h]) 0
  have no : label x ≠ "" := a (v:="") (by decide)
  exact ⟨by simpa using no,a (v:="_") (by decide),a (v:="int") (by decide),a (v:="main") (by decide)⟩

theorem inj {x y} (hx : ThorScalar.name x) (hy : ThorScalar.name y) (e : label x = label y) :
    x = y := by
  have a := congrArg ThorInput.word e
  unfold label at a
  rw [ThorFamilyWords.spelling (ThorFamilyLex.whole hx),
    ThorFamilyWords.spelling (ThorFamilyLex.whole hy)] at a
  simpa only [ThorFamilyLex.decode] using congrArg (List.map Nat.toUInt8) a

theorem ordered {lib f} (h : admissible lib f) : ThorFrontRoles.Ordered (wire lib f) :=
  ThorFrontParse.packetOrdered (ThorFamilyWire.parsed h)

theorem segments (lib f) :
    Segment (wire lib f) 0 (header lib f) ∧
    Segment (wire lib f) (o lib+10) (body (pivot lib f) f.param f.steps (o lib+10) (o lib+9)) ∧
    Segment (wire lib f) (o lib+10+(f.steps.length*5+2))
      (if lib then [] else ThorFamilyRows.entry (close (pivot lib f) f.param f.steps)
        (o lib+10+(f.steps.length*5+2))) := by
  have full : Segment (wire lib f) 0 (ThorFamilyRows.rows lib f) := by
    unfold wire input
    rw [ThorFamilyWire.resolved]
    intro j r e
    rwa [Nat.zero_add]
  unfold ThorFamilyRows.rows at full
  obtain ⟨both,last⟩ := full.split
  obtain ⟨a,b⟩ := both.split
  have n : (header lib f).length = o lib+10 := by cases lib <;> rfl
  simp only [Nat.zero_add,List.length_append,n,ThorFamilyRows.count] at b last
  refine ⟨a,b,?_⟩
  cases lib
  · rw [show o false+10+(f.steps.length*5+2) = 15+f.steps.length*5 by unfold o; simp; omega]
    rw [show o false+10+(f.steps.length*5+2) = 15+f.steps.length*5 by unfold o; simp; omega] at last
    exact last
  · exact last

def reg (w : Wire) (l : Links) (i : Nat) : List Binding :=
  match owner w (build w w.length) l i with
  | none => []
  | some frame =>
    let names := if tag w i == "PolyType" then [i] else ids l i
    names.filterMap fun j => do
      let name ← binderName w l j
      guard (!name.isEmpty && name != "_")
      return ⟨frame,i,j,name⟩

def scan (w : Wire) (l : Links) (i n : Nat) := (List.range' i n).flatMap (reg w l)

theorem split (w l i n k) :
    scan w l i (n+k) = scan w l i n ++ scan w l (i+n) k := by
  unfold scan
  rw [← List.range'_append,Nat.one_mul,List.flatMap_append]

theorem allRows (lib f) : ThorFamilyLookup.table (input lib f) =
    scan (wire lib f) (links (input lib f)) 0 (wire lib f).length := by
  change declarations _ _ _ = _
  unfold declarations
  rw [List.range_eq_range']
  rfl

theorem quiet {w : Wire} {i r} (row : w[i]? = some r)
    (silent : ∀ w a l i, tag w i = r.kind → owner w a l i = none) (l) :
    reg w l i = [] := by
  simp only [reg,silent w (build w w.length) l i (by simp [tag,row])]

theorem named {w : Wire} {l i j frame r}
    (own : owner w (build w w.length) l i = some frame)
    (kind : tag w i ≠ "PolyType") (names : ids l i = [j])
    (slot : w[j]? = some r) (id : r.kind = "Ident")
    (ne : r.name.isEmpty = false) (live : r.name ≠ "_") :
    reg w l i = [⟨frame,i,j,r.name⟩] := by
  have h : r.name ≠ "" := by simpa using ne
  simp only [reg,own,beq_eq_false_iff_ne.mpr kind,Bool.false_eq_true,ite_false,names,List.filterMap_cons]
  simp [binderName,slot,id,guard,h,live]

theorem decl {w : Wire} {i j r l} (order : ThorFrontRoles.Ordered w) (row : w[i]? = some r)
    (kind : r.kind = "Declaration") (par : r.parent = some j) (opens : opensAt w j = true) :
    owner w (build w w.length) l i = some j := by
  rw [owner,show tag w i = "Declaration" by simp [tag,row,kind]]
  exact congrArg some (ThorFamilyScope.outer order row par opens)

end ThorFamilyRegistry
