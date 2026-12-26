import ThorC1Driver
import ThorC15Digits
import ThorC15Cursor
import ThorC15Scan
import ThorC15Parse
import ThorC15Lookup

/- C1.5. Substitute the installed decisions at their modeled interfaces.
   No assumption of a matching native report. The remaining scanner,
   parser, loader, lookup inputs and graph builder are still model code. -/
namespace ThorC15Driver
open ThorFrontProject (Index fetch locals nearest resolve sites)
open ThorC1Bindings (Prefix Bound frontend read)
open ThorSemanticScope (project)
open ThorFrontCatalog (Catalog)
open ThorParsedDelivery (Request)
set_option maxRecDepth 26000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 6000000

open ThorC15Parse ThorFrontParser in
theorem normalOperator {p} (known : p ∈ labels) (s : State)
    (filter : s.filter = false) (same : s.opLine ≤ s.lastLine) (lo : Nat) :
    (lo ≤ rank (context s) p.2 ∧ ((context s).stopIn && ThorFrontParse.memberOp p.2) = false) ↔
    ∃ n ≥ lo, (ThorC15Parse.read source).map (fun prog => evaluate prog s p.1 n) =
      some (rank (context s) p.2,true) := by
  rw [ThorFrontParse.nativeStep known _ (by simp [context,filter]) (by simp [context,same])]
  simp only [ThorC15Parse.operator known,Option.some.injEq,Prod.mk.injEq,true_and]

def frames (idx : Index) (i : Nat) :=
  (ThorC15Index.read ThorC15Index.implementation).bind fun args =>
    (ThorC15Scope.read ThorC15Scope.source).bind fun p =>
      ThorC15Index.scopes args p idx.wire i

def choose (idx : Index) (i : Nat) (name : String) := do
  let chain ← frames idx i
  let policy ← ThorC15Bind.read ThorC15Bind.source
  return ThorC15Bind.select policy name (chain.map (locals idx i))

theorem chooseAt {src idx i} (good : ThorFrontResolve.valid src (Index.wire idx))
    (within : i < idx.wire.length) (name) :
    choose idx i name = some (nearest idx i name) := by
  have path : frames idx i = some (ThorFrontFrames.lexical idx.wire idx.wire.length i) :=
    ThorC15Index.iterate good within
  rw [choose,path]
  have through := ThorC15Bind.agrees idx i name
  unfold ThorC15Bind.lexical at through
  simp only [ThorFrontFrames.compressed (ThorFrontResolve.ordered good) within within within] at through
  exact through

open ThorFrontLookup ThorFrontFrames in
def Indexed (c : Catalog) (f : Nat) (idx : Index) :=
  (ThorC15Scope.read ThorC15Scope.source).map (fun p =>
    idx.packet.input.features.foldl (fun rows f => ThorC15Scope.patched p f rows)
      idx.packet.input.raw) = some idx.wire ∧
  ∀ i, i < idx.wire.length →
    frames idx i = some (lexical idx.wire idx.wire.length i) ∧
    ∀ name, ThorC15Lookup.lookup c f idx.packet i name = some (nearest idx i name) ∧
      choose idx i name = some (nearest idx i name) ∧
      ∀ b, choose idx i name = some (some b) ↔ Admits name b ∧ ∃ pre post,
        ((lexical idx.wire idx.wire.length i).map (locals idx i)).flatten = pre ++ b :: post ∧
          ∀ y ∈ pre, ¬Admits name y

theorem indexed {c fs f idx} (files : ThorParsedIndex.files c = some fs)
    (got : fetch (project fs) f = some idx) : Indexed c f idx := by
  obtain ⟨h,a,slot,view,rfl⟩ := ThorParsedIndex.origin files got
  obtain ⟨_,_,_,good,_⟩ := ThorOccurrenceProject.parsed slot view
  refine ⟨ThorC15Scope.overlays ..,?_⟩
  intro i hi
  refine ⟨ThorC15Index.iterate good hi,fun name =>
    ⟨ThorC15Lookup.lookupExact c f _ good hi name,chooseAt good hi name,?_⟩⟩
  intro b
  rw [chooseAt good hi,← ThorC15Bind.agrees]
  exact ThorC15Bind.hit (ThorFrontResolve.ordered good) hi name b

def Linked (c : Catalog) (fs : ThorSemanticScope.Files) (obs : Prefix) :=
  let p := project fs
  (∀ f idx, fetch p f = some idx → Indexed c f idx) ∧
  (∀ k ∈ sites p, ∀ answer, (k,answer) ∈ obs.2.1.trace ↔
     ThorC15Bind.resolveAt c p k = some answer) ∧
  ∀ f i n row, fetch p f = some i → i.wire[n]? = some row →
    row.kind ∈ ["Ident","PolyType","Selector"] →
      obs.2.1.trace.lookup (f,n) = ThorC15Bind.resolveAt c p (f,n)

theorem linked {img root flags obs} (got : frontend img root flags = some obs) :
    ∃ c fs, read img root flags = some (c,fs) ∧ Linked c fs obs := by
  obtain ⟨c,fs,input,_,_,all,_,queries⟩ := (ThorC1Bindings.checked ..).mp got
  have loaded : ThorParsedIndex.files c = some fs := by
    simp [ThorC1Bindings.read,Option.bind_eq_some_iff] at input
    exact input.2
  refine ⟨c,fs,input,fun _ _ f => indexed loaded f,?_,?_⟩
  · intro k mem ans
    rw [ThorC15Bind.resolved,Option.some.injEq]
    exact all k mem ans
  · intro f i n r file site kind
    rw [ThorC15Bind.resolved]
    exact queries f i n r file site kind

open ThorC15Parse ThorFrontParser in
def Decisions : Prop :=
  (∀ k o, ThorC15Read.branch table k = o ↔ ThorC15Read.Pick k table o) ∧
  (∀ s k n, (ThorC15Parse.read source).map (fun p => evaluate p s k n) =
    some (nativeRank (context s) k,continues (context s) k n)) ∧
  (∀ p ∈ labels, ∀ s : State, s.filter = false → s.opLine ≤ s.lastLine → ∀ lo,
    (lo ≤ rank (context s) p.2 ∧ ((context s).stopIn && ThorFrontParse.memberOp p.2) = false) ↔
      ∃ n ≥ lo, (ThorC15Parse.read source).map (fun prog => evaluate prog s p.1 n) =
        some (rank (context s) p.2,true)) ∧
  (∀ thor ks b ds, ThorC15Scan.stream ThorC15Scan.source thor ks b = some ds ↔
    ThorC15Scan.Inserts thor ks b ds) ∧
  (∀ p ∈ keywords, ∀ prev i, ThorC15Scan.update ThorC15Scan.source p.1 true prev =
    some (ThorInput.terminal ⟨ThorInput.word p.2,i⟩)) ∧
  (∀ pos (xs : List ThorC15Cursor.Rune) as, (∀ r ∈ xs, 0 < r.2) →
    ∃ m, ThorC15Cursor.read ThorC15Cursor.source = some m ∧
      (∀ i, (ThorC15Cursor.run m pos xs (some i::as)).1.head? = some ((xs[i]?).getD (0,0))) ∧
      (ThorC15Cursor.run m pos xs as).2 = ThorC15Cursor.expected pos (xs.take (as.count none)) ∧
      ThorC15Cursor.Strict pos (ThorC15Cursor.run m pos xs as).2) ∧
  (∀ raw as, ThorC15Cursor.FromBytes raw as) ∧
  ThorC15Cursor.readDefault ThorC15Cursor.source = true ∧
  (∀ pos (r : ThorC15Cursor.Rune), (r.1 = 65279 → 0 < pos) →
    (ThorC15Cursor.report pos r).map Prod.fst ++
      ThorC15Cursor.unexpected pos (pos+r.2) r.1 = [pos]) ∧
  (∀ pos xs, ∃ p, ThorC15Escape.read ThorC15Escape.source = some p ∧
      (ThorC15Digits.execute p pos xs).toOption = ThorFrontLex.escapeWidth xs ∧
      (∀ n, (ThorC15Digits.body p xs.length pos 0 xs).toOption = some n ↔ ThorFrontLex.Units xs n) ∧
      (∀ tail width base acc, xs.length < width → (∀ c ∈ xs, ThorFrontLex.hex c < base) →
        (∀ c ∈ List.head? tail, base ≤ ThorFrontLex.hex c) →
        ThorC15Digits.digits p.1 base width pos acc (xs ++ tail) =
          .error (pos + xs.length,ThorC15Digits.fault tail)) ∧
      ∀ op ∈ [p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2], ∀ ds, ThorC15Digits.Fits p.1 op.2.1 op.1 0 ds) ∧
  (∀ f b, (∃ g, ThorC15Bind.read ThorC15Bind.source = some g ∧ ThorC15Bind.Eval f g b) ↔
    (b = true ↔ ThorFrontPolicy.Visible f))

theorem decisions : Decisions :=
  ⟨fun _ _ => ThorC15Read.first .., ThorC15Parse.execute,fun _ h => normalOperator h,
    ThorC15Scan.trace,fun _ h => ThorC15Scan.keyword h,ThorC15Cursor.correspondence,
    ThorC15Cursor.fromBytes,ThorC15Cursor.recovered,ThorC15Cursor.exactlyOne,
    ThorC15Digits.correspondence,ThorC15Bind.installed⟩

theorem fromRequest (r : Request) (h argv dirs w) :
    Decisions ∧
    match ThorC1Driver.launch r h argv dirs w with
    | none => ThorShipReads.run w (ThorShipInput.snapshot argv dirs) = none ∨
        ThorC1Input.flags argv.flags = none
    | some result =>
      ∃ img flags, ThorShipReads.run w (ThorShipInput.snapshot argv dirs) = some img ∧
        ThorC1Input.load argv img.disk = some (img,flags) ∧
        ((flags.map ThorC1Input.encode).Sublist argv.flags ∧ ∀ f ∈ flags, f.1 ≠ "") ∧
        (∀ key d, ThorFrontFiles.value flags (.config key d) =
          some ((ThorC1Input.lookup key argv.flags).getD d)) ∧
        ThorC1Input.Target argv img ∧
        (∀ e, e ∈ img.disk ↔ ThorC1Input.Listed w dirs e) ∧
        result = ThorParsedDelivery.dispatch {r with flags} img h ∧
        ThorC1Driver.Claim {r with flags} img h ∧
        ∀ obs, frontend img r.root flags = some obs →
          ∃ c fs, read img r.root flags = some (c,fs) ∧ Linked c fs obs := by
  refine ⟨decisions,?_⟩
  have base := ThorC1Driver.fromRequest r h argv dirs w
  cases step : ThorC1Driver.launch r h argv dirs w <;> rw [step] at base
  · exact base
  · obtain ⟨img,f,a,b,c,d,e,g,hit,ok⟩ := base
    exact ⟨img,f,a,b,c,d,e,g,hit,ok,fun _ seen => linked seen⟩

end ThorC15Driver
