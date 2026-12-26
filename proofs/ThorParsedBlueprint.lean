import ThorParsedClosed

/- First-order input to body assembly. Erase parser bookkeeping only
   after binding and mandatory review. Keep the full wire, links, scopes,
   resolutions and literal spellings. A record lookup still uses the same
   table and depth as it did during layout. No code or handler supplied. -/
namespace ThorParsedBlueprint
open ThorSemanticSites (File kind bytesAt)
open ThorParsedOperand (Binding Values Vars)
open ThorParsedRegion (Start)
open ThorFrontCatalog (World)
open ThorParsedFrame (depthOf)
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000

structure Seed where
  abi : ThorElabLayout.ABI
  lengths : List Nat
  records : ThorFrontStructure.Table
  file : Nat
  bytes : List Nat
  arena : ThorSyntaxPacket.Arena
  table : List ThorFrontResolve.Observation
  calls : Binding
  constants : Values
  profile : ThorInvokePlan.Profile
  results : List (ThorLocalTyping.Id × ThorExpressions.Value)
  vars : Vars
  base : Nat
  body : Nat
  deriving DecidableEq

def sizes (w : World) := w.catalog.hs.map fun h => h.source.raw.length

def layoutWorld (ns : List Nat) (rs : ThorFrontStructure.Table) : World :=
  ⟨⟨ns.map (fun n => {source := ⟨"","",List.replicate n 0⟩,active := true}),[],[]⟩,rs,[],[]⟩

theorem depth (w : World) :
    depthOf (layoutWorld (sizes w) w.records) = depthOf w := by
  simp only [depthOf,layoutWorld,sizes,List.map_map,List.foldl_map,Function.comp_def,List.length_replicate]

def cleaned (u : File) : ThorSyntaxPacket.Arena :=
  (({u.arena.1.1 with separators := [],edits := []},{u.d with immutables := []}),u.w,u.l)

-- Only an immutable declaration's single-byte marker can be erased
-- here. All text at literal positions is retained, even in a malformed
-- overlap. In particular a ':>' in a string is never a separator.
def normalize (u : File) : List Nat := u.bytes.zipIdx.map fun (b,i) =>
  if b == 62 && u.arena.1.1.edits.contains (i,i+1,"=") && u.bytes[i-1]? == some 58 then 61 else b

def preserve (u : File) (bs : List Nat) :=
  (List.range u.w.length).all fun i => kind u i != "Literal" ||
    bytesAt u i == bytesAt {u with bytes := bs} i

def spelling (u : File) := if preserve u (normalize u) then normalize u else u.bytes

theorem literal {u : File} {i : Nat} (inside : i < u.w.length) (lit : kind u i = "Literal") :
    bytesAt u i = bytesAt {u with bytes := spelling u,arena := cleaned u} i := by
  unfold spelling
  split
  · next h =>
    have eq := List.all_eq_true.mp h i (List.mem_range.mpr inside)
    simp only [lit,bne_self_eq_false,Bool.false_or,beq_iff_eq] at eq
    exact eq
  · rfl

def record (x : Start) (ds : Binding) (vs : Values) : Seed :=
  let c := x.ctx
  ⟨c.abi,sizes c.world,c.world.records,c.file,spelling c.unit,cleaned c.unit,c.unit.table,
    ds,vs,x.header.profile,x.header.results,x.vars,x.base,x.body⟩

def expand (x : Seed) : Start :=
  ⟨⟨x.abi,layoutWorld x.lengths x.records,x.file,⟨x.bytes,x.arena,x.table⟩,x.calls,x.constants,[]⟩,
   {profile := x.profile,cfg := x.abi.cfg,results := x.results},x.vars,x.base,x.body⟩

theorem retains (x ds vs) :
    let y := expand (record x ds vs)
    y.ctx.abi = x.ctx.abi ∧ y.ctx.file = x.ctx.file ∧ y.ctx.world.records = x.ctx.world.records ∧
    depthOf y.ctx.world = depthOf x.ctx.world ∧ y.ctx.unit.w = x.ctx.unit.w ∧
    y.ctx.unit.l = x.ctx.unit.l ∧ y.ctx.unit.d.scopeMarks = x.ctx.unit.d.scopeMarks ∧
    y.ctx.unit.table = x.ctx.unit.table ∧ y.ctx.calls = ds ∧ y.ctx.constants = vs ∧
    y.header.profile = x.header.profile ∧ y.header.results = x.header.results ∧
    y.vars = x.vars ∧ y.base = x.base ∧ y.body = x.body ∧
    ∀ i, i < x.ctx.unit.w.length → kind x.ctx.unit i = "Literal" →
      bytesAt x.ctx.unit i = bytesAt y.ctx.unit i := by
  exact ⟨rfl,rfl,rfl,depth _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => literal⟩

end ThorParsedBlueprint
