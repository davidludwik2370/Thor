import Joint
import OwnExamples
import PickChecks
import MemoChecks
import StageChecks
import ExitChecks

namespace Practical.Joint.Checks
open PartC Production Production.Standard.General Control
open Own.Examples Own.Witness Agreement.Cases Generic.Checks
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev Arg := Callee × Expr.Bytes × Lifetime.AccessPath
def actual : Arg := (hd.key,[6,6,6],arg)
def content (v : Arg) := v.2.1
def body : Linking.Definition Arg Ground :=
  ⟨hd,fun _ vs _ => .finish (.ret (mark 10) (vs.map Linking.Input.value))⟩
def machine : Control.Project Arg :=
  ⟨8,by decide,Linking.table [[body]],fun _ => none,fun _ => []⟩
def row : Linking.Input Arg Ground :=
  ⟨hd.inputs.head (by decide),slot (mark 3,hd.key.2) false 1,actual⟩
def late (n : Nat) : Exits.Registration Arg := ⟨n,fun _ => Control.skip⟩
def call : Call Arg where
  project := machine
  modules := [[body]]
  defn := body
  key := hd.key
  checked := true
  resolve := fun xs => xs.head?.map Prod.fst
  target := values [actual]
  atUse := mark 9
  args := [values [actual]]
  ptr := [actual]
  saved := [actual]
  packs := [[actual]]
  locals := [row]
  pos := mark 10
  result := [actual]
  start := pair.2
  captured := pair.2
  entry := pair.2
  returned := pair.2
  final := pair.2
  n := 1
  j := 1
  l := 1
  m := 2
  last := 2
  xs := []
  ys := []
  zs := []
  ds := [late 3,late 4]
  tail := [(4,[]),(3,[])]
  path := arm 0 0
  facts := .one leftRight
  owner := 0
  base := x
  loan := arg
  decode := fun v => some v.2.2
  offset := 0
  width := 2

theorem ready : Ready call := by
  refine ⟨Control.finish _ _ _,.pass (h := hd) (n := 1) (locals := [row]) rfl (.same _),
    rfl,?_,rfl,rfl,rfl,link,permission,passed,by decide,List.mem_cons_self,
    fun _ => Control.finish _ _ _,?_⟩
  · exact .next (left := []) (right := []) (xs := [actual]) (ys := [])
      (Control.finish _ _ _) (.empty _ _)
  · exact .step (d := late 4) (ds := [late 3]) (vs := []) (Control.finish _ _ _)
      (.step (d := late 3) (vs := []) (Control.finish _ _ _) (.empty _ _))

open Memo.Checks
def sample : EditRun where
  input := {Exit.Checks.input with source := world 4}
  edits := Exit.Checks.edits
  plan := .ask dep (fun _ => .ready Host.Tests.rt)
  effects := []
  rt := Host.Tests.rt
  log := [.read dep (.data [4])]
  disk := disk
  program := program
  decode := decoder
  slot := "x"
  raw := [1,2]
  key := item
  reply := reply
  trace := [(dep,.data [4])]
  slots := 2
  count := 3

theorem prepared : Prepared sample := by
  refine ⟨.ask (v := .data [4]) rfl (.ready _),rfl,rfl,rfl,?_,?_,provenance.1,by decide⟩
  · intro q v h
    change (q,v) ∈ [(dep,ThorShipReads.Value.data [4])] at h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    exact List.mem_cons_self
  · intro q v h
    change Stage.HostTrace.Event.read q v ∈ [.read dep (.data [4])] at h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    exact (by decide : (".","rates") ∉ [("/p","x.thor")])

theorem witness : Results call sample content :=
  compose ready prepared ⟨actual,List.mem_cons_self,rfl,rfl⟩

theorem selected (a : Spec.Selection.Input) :
    (Spec.Selection.best (Pick.Checks.ranked a 1) [hd,Pick.Checks.right]).map
      Linking.Head.key = [call.key] :=
  Joint.selection call witness.resolution _ _ _ (List.Perm.swap _ _ []) (Pick.Checks.distance a).1

open Source.Sequence.Fold

def criteria (distance : Nat) : Ranking.Group where
  syntaxAtCall := ⟨"apply",[]⟩
  conversions := fun _ => []
  spread := false
  pack := fun _ _ => none
  view := fun _ => ⟨⟨"apply",[]⟩,[],0⟩
  declaration := fun _ => ⟨hd,[],[],[],false⟩
  scheme := fun _ => ⟨[],[],none,false⟩
  native := fun k => ⟨[.actual (if k.1 == mark 3 then distance else 0)],0⟩

def contenders (cost : Nat) :=
  Pick.winners (fun k => ((criteria cost).native k).features) (Ranking.score (criteria cost))

theorem concrete_rank :
    (contenders 1 [hd,Pick.Checks.right]).map Linking.Head.key = [call.key] ∧
    (contenders 0 [hd,Pick.Checks.right]).map Linking.Head.key ≠ [call.key] ∧
    call.key ≠ Pick.Checks.right.key := by
  exact ⟨witness.resolution (fun k => ((criteria 1).native k).features)
    (Ranking.score (criteria 1)) [Pick.Checks.right,hd] _ (List.Perm.swap _ _ []) rfl,
    by decide +kernel,by decide +kernel⟩

theorem wrong_bytes : ¬LocalMatch call sample (fun _ => [6,6]) := by
  rintro ⟨v,_,_,bad⟩
  have eq := witness.result.symm.trans bad
  exact (by decide +kernel : some (Expr.copies [6] 3) ≠ some [6,6]) eq

theorem wrong_order : ¬Cleaned {call with tail := call.tail.reverse} := by
  intro accepted
  exact (by decide : [3,4] ≠ ([3,4] : List Nat).reverse) accepted.1

theorem touched :
    let moved := {sample with edits := [⟨".","rates",[4],[5]⟩]}
    ¬ Prepared moved ∧ ¬ Cached moved ∧ ¬ Transformed moved := by
  intro moved
  refine ⟨fun ok => ?_,fun ok => ?_,fun ok => ?_⟩
  · exact ok.disjoint dep (.data [4]) List.mem_cons_self List.mem_cons_self
  · have bad : none = some reply := ok.1
    contradiction
  · have bad : none = some (Expr.copies [6] 3) := ok
    contradiction

end Practical.Joint.Checks
