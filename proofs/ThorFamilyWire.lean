import ThorFamilyMarks

/- The semantic reader gets the specified rows and unmodified byte
   spans. Both overlays in this grammar are annotations only. -/
namespace ThorFamilyWire
open ThorFamilyLex (pivot next)
open ThorFamilyMarks (info expected)
open ThorFamilyBody (close)
open ThorFamilyParse (raw)
open ThorFamilyRows (rows)
open ThorScalar (admissible)
open ThorFrontParse
open ThorFrontOverlay
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def endSpan : Nat → ThorScalar.Bytes → List ThorScalar.Step → ThorIndexRoute.Span
  | p,x,[] => extent (ThorFamilyWords.token x (p+4))
  | p,x,a::as => endSpan (next p x a) a.localName as

theorem columns (p x xs) :
    (info p x xs).features = [⟨"ImplicitReturn",endSpan p x xs,some (0,0)⟩] ∧
    (info p x xs).parts = [] ∧ (info p x xs).promoted = [] ∧ (info p x xs).extras = [] := by
  induction xs generalizing p x with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a as ih => exact ih (next p x a) a.localName

def tags (lib : Bool) (f : ThorScalar.File) : List Feature :=
  let p := pivot lib f
  [⟨"ImplicitReturn",endSpan p f.param f.steps,some (0,0)⟩,
   ⟨"PureFunction",((ThorFamilyPlan.derived lib f).start,close p f.param f.steps+1),some (0,0)⟩]

def packet (lib : Bool) (f : ThorScalar.File) : Packet :=
  let w := rows lib f
  let m := expected lib f
  let storage := w.zipIdx.filterMap fun (r,i) =>
    if r.kind == "Declaration" && m.muts.contains r.span.1 then some i else none
  ⟨⟨w,tags lib f,storage,[],[]⟩,m.separators,m.edits,[]⟩

theorem full {lib f} (ok : admissible lib f) :
    ThorFamilySyntax.packet lib f = packet lib f := by
  have wire : emit (ThorFamilySyntax.root lib f) 0 none = rows lib f :=
    ThorFamilyRows.layout ok
  obtain ⟨fs,ps,pr,es⟩ := columns (pivot lib f) f.param f.steps
  simp only [ThorFamilySyntax.packet,exportTree,ThorFamilyMarks.exactMarks ok,wire,
    packet,expected,fs,ps,pr,es]
  rfl

theorem parsed {lib f} (ok : admissible lib f) :
    derive (raw lib f) = some (packet lib f) := by
  rw [ThorFamilySyntax.parsed ok,full ok]

theorem selected {lib f} (ok : admissible lib f) {filename}
    (thor : thorMode filename false) :
    forFile filename false (raw lib f) = some (packet lib f) := by
  simp [forFile,parsed ok,thor]

theorem unchanged (w : ThorIndexFrontend.Wire) {t : Feature}
    (h : ["PureFunction","PureFunctionType","ImplicitReturn"].contains t.tag) :
    oneFeature t w = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp only [oneFeature,patch,h,ite_true,ih,ite_self]

theorem resolved (lib f) :
    ThorFrontResolve.rows (packet lib f).input = rows lib f := by
  simp only [ThorFrontResolve.rows,packet,applyAll,tags,List.foldl_cons,List.foldl_nil]
  rw [unchanged _ (by rfl),unchanged _ (by rfl)]

theorem handoff {lib f} (ok : admissible lib f) {filename}
    (thor : thorMode filename false) :
    (forFile filename false (raw lib f)).map (fun p => ThorFrontResolve.rows p.input) =
      some (rows lib f) := by
  rw [selected ok thor,Option.map_some,resolved]

end ThorFamilyWire
