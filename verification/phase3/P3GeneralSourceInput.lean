import P3GeneralFileRules
import P3GeneralRequestKey

/- The independent source path starts with the same bytes as Syntax.Project.
   Read replies through the effective world. Keep the file and its parse
   together, since both occurrence policy and binding need the former. -/
namespace Production.Standard.General.Source.Raw
open PartC (Platform Input)
open ThorFrontDiscovery (Entry)
open ThorShipReads (World run)
set_option autoImplicit false

open ThorFrontParse

-- Keep the original nested tree for structural interpretation. Export it
-- only to use the existing position and binding judgments.
abbrev Page := Frontend.Unit × Tree

def packet (p : Page) : Packet :=
  let out := exportTree p.1.file.raw p.2
  if thorMode p.1.file.name false then out else {out with separators := []}

def root (u : Frontend.Unit) : Option Tree := do
  let kw::pkg::semi::body := continuations u.file.raw (join u.pieces) | none
  guard (txt kw == "package" && isName pkg && txt semi == ";")
  let ds ← Frontend.Declarations.parse body
  let tree := Frontend.fileNode u kw pkg ds
  unless thorMode u.file.name false do guard (common (exportTree u.file.raw tree))
  return tree

theorem exportExact (u : Frontend.Unit) :
    (root u).map (fun t => packet (u,t)) = Frontend.packet u false := by
  unfold root Frontend.packet
  generalize continuations u.file.raw (join u.pieces) = ts
  rcases ts with _|⟨kw,_|⟨pkg,_|⟨semi,body⟩⟩⟩ <;> try rfl
  cases h : thorMode u.file.name false <;> cases d : Frontend.Declarations.parse body <;>
    simp [packet,h,d,guard] <;> repeat' first | split | rfl

abbrev Files := List Page

def packets (fs : Files) : Syntax.Trees := fs.map fun f => (f.1.file,packet f)

def parse (img : ThorFrontDiscovery.Image) : List Entry → Option Files
  | [] => some []
  | e :: es => do
    let u ← Frontend.select img e
    let some page := u | parse img es
    return (page,← root page) :: (← parse img es)

-- Equality of lists matters. Membership alone loses order and multiplicity.
theorem syntaxExact (img es) :
    (parse img es).map packets = Syntax.trees img es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [Syntax.trees,parse,← ih]
    unfold Syntax.file
    cases sel : Frontend.select img e with
    | none => rfl
    | some u =>
      cases u with
      | none => cases parse img es <;> rfl
      | some page =>
        have src := (Frontend.original sel).1
        simp only [bind,Option.bind_some]
        rw [← exportExact]
        cases root page <;> cases parse img es <;> simp [packets,src]

theorem filesExact {img es fs} (ok : parse img es = some fs) :
    FileRules.pages img es = some (fs.map Prod.fst) := by
  induction es generalizing fs with
  | nil => cases ok; rfl
  | cons e es ih =>
    rw [parse] at ok
    rw [FileRules.pages]
    cases sel : Frontend.select img e with
    | none => rw [sel] at ok; contradiction
    | some u =>
      rw [sel] at ok
      cases u with
      | none => simp [ih ok]
      | some page =>
        simp only [bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq] at ok
        obtain ⟨_,_,tail,more,rfl⟩ := ok
        simp [ih more]

def config (p : Platform) (i : Origins.Prepared) : Option ThorFrontDiscovery.Image :=
  Imports.setup ⟨i.command.action,p.host,i.command.flagsForSelection,
    (i.settings p).collections,[]⟩

-- Overlay bytes are already in the effective file replies.
theorem configExact (p x i) :
    config p i = (Syntax.config p x i).map (fun img => {img with overlay := []}) := by
  cases h : Syntax.config p x i with
  | some img => exact Syntax.eraseOverlay h
  | none =>
    simp only [config,Syntax.config,Imports.setup,ThorShipInput.config,
      ThorShipInput.targets] at h ⊢
    repeat' split at h
    all_goals simp_all

def follow (p : Platform) (i : Origins.Prepared) :=
  Imports.queue (Imports.library p i.root)

def finish (img : ThorFrontDiscovery.Image) (q : Physical.Walk) : Option Files := do
  guard (q.pending.isEmpty)
  parse {img with disk := q.sources} q.sources

noncomputable def read (w : World) (p : Platform) (i : Origins.Prepared) : Option Files := do
  let img ← config p i
  finish img (← Discovery.discover w (follow p i img) i.root)

variable {p : Platform} {x : Input} {i : Origins.Prepared} {ts : Syntax.Trees}

theorem project (start : run (Physical.effective x) (Origins.prepare p (Origins.request x)) = some i) :
    (read (Physical.effective x) p i).map packets = some ts ↔ Syntax.Project p x ts := by
  unfold read
  rw [configExact p x i]
  constructor
  · intro ok
    cases cfg : Syntax.config p x i with
    | none => rw [cfg] at ok; contradiction
    | some img =>
      rw [cfg] at ok
      simp only [Option.map_some,bind,Option.bind_some,finish,guard,
        Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
      obtain ⟨fs,⟨q,done,_,closed,parsed⟩,rfl⟩ := ok
      have stop : q.pending = [] := by split at closed <;> simp_all
      refine ⟨i,img,q,start,cfg,(Discovery.reached.mp done).1,stop,?_⟩
      rw [← Syntax.ignoreOverlay,← syntaxExact]
      rw [parsed]
      rfl
  · rintro ⟨src,img,q,prep,opts,path,ended,done⟩
    cases Option.some.inj (prep.symm.trans start)
    rw [opts]
    have hit : Discovery.discover (Physical.effective x)
        (follow p i {img with overlay := []}) i.root = some q :=
      Discovery.reached.mpr ⟨path,.inl ended⟩
    change (Discovery.discover (Physical.effective x)
      (follow p i {img with overlay := []}) i.root |>.bind
        (finish {img with overlay := []})).map packets = _
    rw [hit,Option.bind_some,finish]
    simp only [ended,List.isEmpty_nil,guard,↓reduceIte,bind,Option.pure_def,Option.bind_some]
    rw [← Syntax.ignoreOverlay] at done
    exact (syntaxExact _ _).trans done

end Production.Standard.General.Source.Raw
