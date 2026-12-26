import P3Syntax

/- Use as many read steps as the input needs. The index is bound by
   the semantics, never a compiler setting. A missing answer is distinct
   from an answered read which reports a missing import. -/
namespace Production.Search
open ThorShipReads
set_option autoImplicit false
variable {α β : Type}

def Below (t u : ThorShipReads.Task α) := ∀ w r, capture w t = some r → capture w u = some r

theorem refl (t : ThorShipReads.Task α) : Below t t := fun _ _ h => h

theorem after (t : ThorShipReads.Task α) {f g : α → ThorShipReads.Task β} (h : ∀ a, Below (f a) (g a)) :
    Below (ThorShipReads.bind t f) (ThorShipReads.bind t g) := by
  induction t with
  | done a => exact h a
  | fail => exact refl _
  | ask q k ih =>
    intro w r ran
    simp only [ThorShipReads.bind,capture,Option.bind_eq_some_iff,Option.map_eq_some_iff] at *
    obtain ⟨v,ans,x,hit,eq⟩ := ran
    exact ⟨v,ans,x,ih v w x hit,eq⟩

theorem bindLog {w : World} {t : ThorShipReads.Task α} {f : α → ThorShipReads.Task β} {b log}
    (h : capture w (ThorShipReads.bind t f) = some (b,log)) :
    ∃ a before later, capture w t = some (a,before) ∧ capture w (f a) = some (b,later) ∧
      log = before ++ later := by
  induction t generalizing log with
  | done a => exact ⟨a,[],log,rfl,h,rfl⟩
  | fail => contradiction
  | ask q k ih =>
    simp only [ThorShipReads.bind,capture,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
    obtain ⟨v,ans,⟨b,rest⟩,ok,eq⟩ := h
    cases eq
    obtain ⟨a,pre,post,x,y,rfl⟩ := ih v ok
    exact ⟨a,(q,v)::pre,post,by simp [capture,ans,x],y,rfl⟩

theorem before {t u : ThorShipReads.Task α} (h : Below t u) (f : α → ThorShipReads.Task β) :
    Below (ThorShipReads.bind t f) (ThorShipReads.bind u f) := by
  rintro w ⟨b,log⟩ read
  obtain ⟨a,pre,post,seen,thenRead,rfl⟩ := bindLog read
  have yes := h _ _ seen
  clear read seen h
  induction u generalizing pre with
  | done v =>
    cases yes
    exact thenRead
  | fail => contradiction
  | ask q k ih =>
    simp only [capture,Option.bind_eq_some_iff,Option.map_eq_some_iff] at yes
    obtain ⟨v,ans,⟨a,rest⟩,ok,eq⟩ := yes
    cases eq
    simp [ThorShipReads.bind,capture,ans,ih v rest ok]

theorem runs {t u : ThorShipReads.Task α} (h : Below t u) {w a} (ok : run w t = some a) :
    run w u = some a := by
  rw [← agreement] at ok ⊢
  obtain ⟨p,read,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [h _ _ read]; rfl

def recover : ThorShipReads.Task α → ThorShipReads.Task (Option α)
  | .done v => .done (some v)
  | .fail => .done none
  | .ask q k => .ask q fun v => recover (k v)

theorem hit {w : World} {t : ThorShipReads.Task α} {v} (ok : run w t = some v) :
    run w (recover t) = some (some v) := by
  induction t with
  | done => cases ok; rfl
  | fail => contradiction
  | ask q k ih =>
    obtain ⟨x,r,v⟩ := Option.bind_eq_some_iff.mp ok
    simp [recover,run,r,ih x v]

-- Witness selection is harmless because stabilization fixes the complete
-- pair of returned value and ordered read trace at every greater depth.
noncomputable def limit (w : World) (t : Nat → ThorShipReads.Task α) : Option (α × Trace) := by
  classical
  exact if h : ∃ r, ∃ n, capture w (t n) = some r then some h.choose else none

theorem reaches {w} {t : Nat → ThorShipReads.Task α} (mono : ∀ i j, i ≤ j → Below (t i) (t j)) {r} :
    limit w t = some r ↔ ∃ n, capture w (t n) = some r := by
  classical
  unfold limit
  split
  · rename_i h
    constructor
    · intro eq
      exact Option.some.inj eq ▸ h.choose_spec
    · rintro ⟨j,k⟩
      obtain ⟨i,c⟩ := h.choose_spec
      exact (mono i (i+j) (by omega) _ _ c).symm.trans (mono j (i+j) (by omega) _ _ k)
  · rename_i h
    exact ⟨(by intro bad; cases bad),fun e => (h ⟨_,e⟩).elim⟩

end Production.Search

namespace Production.Syntax
open PartC (Platform)
open Physical
open ThorShipReads (run World)
open ThorFrontDiscovery (Image)
open Search
set_option autoImplicit false

inductive View where
  | complete (active : Trees)
  | incomplete (position : Walk)
  | options

def finish (img : Image) (q : Walk) : View :=
  match trees {img with disk := q.sources} q.sources with
  | some ts => .complete ts
  | none => .incomplete q

def visit (lib : Imports.Library) (img : Image) (q : Walk) : Nat → ThorShipReads.Task View
  | 0 => .fail
  | n+1 =>
    if q.pending = [] then .done (finish img q)
    else ThorShipReads.bind (recover (advance (Imports.queue lib img) q)) fun
      | none => .done (.incomplete q)
      | some next => visit lib img next n

theorem stable (lib img q i j) (h : i ≤ j) :
    Below (visit lib img q i) (visit lib img q j) := by
  induction i generalizing j q with
  | zero => intro w r ok; contradiction
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [visit,visit]
      split
      · exact Search.refl _
      · apply Search.after
        rintro (_|next)
        · exact Search.refl _
        · exact ih next j (by omega)

theorem arrival {w lib img root q n value}
    (walk : Walked w (Imports.queue lib img) root q)
    (ok : run w (visit lib img q n) = some value) :
    ∃ depth, run w (visit lib img (initial root) depth) = some value := by
  induction walk generalizing n with
  | start => exact ⟨n,ok⟩
  | @more old next _ pending advanced ih =>
    apply ih (n := n+1)
    rw [visit,ite_eq_right pending,ThorShipReads.chain,hit advanced]
    exact ok

-- All bytes already include overlay replacements. Configuration for the
-- read-only walk needs no second copy of the open documents.
def read (p : Platform) (src : Origins.Prepared) (n : Nat) : ThorShipReads.Task View :=
  match Imports.setup ⟨src.command.action,p.host,src.command.flagsForSelection,
      (src.settings p).collections,[]⟩ with
  | none => .done .options
  | some img => visit (Imports.library p src.root) img (initial src.root) n

theorem grows (p src i j) (h : i ≤ j) : Below (read p src i) (read p src j) := by
  unfold read
  split
  · exact Search.refl _
  · exact stable _ _ _ _ _ h

theorem eraseOverlay {req img} (ok : Imports.setup req = some img) :
    Imports.setup {req with overlays := []} = some {img with overlay := []} := by
  cases req
  simp only [Imports.setup,ThorShipInput.config,ThorShipInput.targets] at ok ⊢
  repeat' split at ok
  all_goals simp_all <;> subst img <;> simp

theorem ignoreOverlay (img : Image) (sources : List ThorFrontDiscovery.Entry) :
    trees {img with overlay := []} sources = trees img sources := by
  induction sources with
  | nil => rfl
  | cons e es ih => rw [trees,trees,ih]; rfl

theorem completed {p x ts input} (yes : Project p x ts)
    (prepared : run (effective x) (Origins.prepare p (Origins.request x)) = some input) :
    ∃ n, run (effective x) (read p input n) = some (.complete ts) := by
  obtain ⟨s,img,q,prep,cfg,walk,ended,done⟩ := yes
  rw [prep] at prepared
  cases prepared
  have step : Walked (effective x)
      (Imports.queue (Imports.library p input.root) {img with overlay := []}) input.root q := walk
  unfold read
  have eq := eraseOverlay cfg
  simp only at eq
  rw [eq]
  apply arrival (n := 1) step
  have parsed := ignoreOverlay {img with disk := q.sources} q.sources
  rw [done] at parsed
  simp only [visit,ended,↓reduceIte,run,finish]
  simp only at parsed
  rw [parsed]

end Production.Syntax
