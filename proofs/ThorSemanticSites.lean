import ThorSemanticScope
import ThorSyntaxPacking
import ThorPermitGraph

/- Single-file static projections. Locations are original UTF-8 offsets.
   References use declaration AND slot identity. Byte lookup cannot
   distinguish a grouped declaration from its first binder. -/
namespace ThorSemanticSites
open ThorIndexFrontend (Wire Links Row)
open ThorSyntaxPacket (Arena)
open ThorTyped (Site)
open ThorFrontResolve (rows links edge ids)
open ThorFrontFrames (tag)
open ThorPermitAccess (Error)

structure File where
  bytes : List Nat
  arena : Arena
  table : List ThorFrontResolve.Observation

def File.w (f : File) : Wire := f.arena.2.1
def File.l (f : File) : Links := f.arena.2.2
def File.d (f : File) := f.arena.1.2

def openFile (name : String) (bytes : List Nat) : Option File := do
  let a ← ThorSemanticScope.cold name bytes
  guard (ThorFrontResolve.valid bytes a.2.1)
  return ⟨bytes,a,ThorFrontResolve.observe a.1.1.input⟩

def children (f : File) (n : Nat) := ThorSyntaxPacking.owners f.w.zipIdx n
def group (f : File) (n : Nat) (key : String) :=
  f.l[n]?.bind fun e => e.groups.lookup key

def kind (f : File) (n : Nat) := tag f.w n
def name (f : File) (n : Nat) := (f.w[n]?.map Row.name).getD ""
def op (f : File) (n : Nat) := (f.w[n]?.map Row.op).getD ""
def site (f : File) (n : Nat) : Site :=
  let s := ThorFrontResolve.interval f.w n
  ⟨0,s.1,s.2⟩

def bytesAt (f : File) (n : Nat) :=
  let s := site f n
  (f.bytes.drop s.first).take (s.last-s.first)

def target (f : File) (n : Nat) : Option (Nat × Nat) := f.table[n]?.bind (·.2.2.1)

def builtin (f : File) (n : Nat) (label : String) :=
  kind f n == "Ident" && name f n == label && (target f n).isNone

def scopedOwner (f : File) (n : Nat) :=
  f.d.scopeMarks.any fun m => m.1 == (site f n).first

def locked (f : File) (d : Nat) :=
  (ids f.l d).head?.any fun first =>
    f.d.immutables.any fun mark => mark.1 == (site f first).first

def write (f : File) (n : Nat) : Option Error := do
  let (decl,slot) ← target f n
  if !locked f decl then none else
    some ⟨site f n,site f slot,.frozen⟩

-- A pointer or index write requires a separate path check. Never strip
-- a selector and diagnose it as assignment of its base pointer.
def directWrites (f : File) := (List.range f.w.length).flatMap fun n =>
  if kind f n == "Assignment" then
    ((group f n "lhs").getD []).filter fun i => kind f i == "Ident"
  else []

def directError (f : File) := ThorPermitGraph.first (write f) (directWrites f)

theorem exactWrite {f n e} : write f n = some e ↔
    ∃ d slot first mark, target f n = some (d,slot) ∧ (ids f.l d).head? = some first ∧
      mark ∈ f.d.immutables ∧ mark.1 = (site f first).first ∧
      e = ⟨site f n,site f slot,.frozen⟩ := by
  cases h : target f n with
  | none => simp [write,h]
  | some b =>
    obtain ⟨d,x⟩ := b
    cases g : (ids f.l d).head? <;> simp [write,h,locked,g,and_assoc] <;> grind

theorem writes (f) : directError f = none ↔
    ∀ n ∈ directWrites f, ∀ d slot, target f n = some (d,slot) → locked f d = false := by
  rw [directError,ThorPermitGraph.every]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro _
  cases h : target f n with
  | none => simp [write,h]
  | some b => cases b; simp [write,h]

theorem provenance {name raw f} (ok : openFile name raw = some f) :
    ∃ p d, ThorFrontParse.forFile name false raw = some p ∧
      ThorFrontGrammar.PositionEvidence raw p d ∧
      f = ⟨raw,ThorSyntaxPacket.assemble (p,d),ThorFrontResolve.observe p.input⟩ ∧
      ThorFrontRoles.Ordered f.w ∧ ThorFrontResolve.valid raw f.w = true := by
  obtain ⟨a,cold,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨p,d⟩,r,rfl⟩ := Option.map_eq_some_iff.mp cold
  simp [ThorSemanticScope.readFile,Option.bind_eq_some_iff] at r
  simp [guard,Option.bind_eq_some_iff] at rest
  obtain ⟨valid,rfl⟩ := rest
  exact ⟨p,d,r.1,ThorFrontGrammar.positionsExact.mp r.2,rfl,
    ThorFrontParse.fileOrdered r.1,valid⟩

end ThorSemanticSites
