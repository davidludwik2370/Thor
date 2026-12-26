import PhaseTwo

/- The open filesystem is observed through reads. Directory enumeration
   contains regular file names. A missing reply is distinct from a
   successful negative lookup. Overlay entries are canonical and precede
   the disk even for a file absent from the directory. -/
namespace Production.Physical
open PartC
open ThorInput (Bytes)
open ThorFrontDiscovery (Entry sourceName ordered reordered)
open ThorShipReads (Query World run capture Trace)
set_option autoImplicit false

def overrideAt (es : List Entry) (dir name : String) : Option Bytes :=
  ((es.map fun e => (e.key,e.raw)).lookup (dir,name))

def effective (x : Input) : World
  | .file dir name =>
    match overrideAt x.overlays dir name with
    | some b => some (.data b)
    | none => x.source (.file dir name)
  | .listing dir =>
    match x.source (.listing dir) with
    | some (.members names) =>
      let additional := (x.overlays.filter fun e => e.dir == dir).map Entry.name
      some (.members ((names ++ additional).eraseDups))
    | r => r
  | q => x.source q

theorem shadows {x : Input} {dir file b} (ok : overrideAt x.overlays dir file = some b) :
    effective x (.file dir file) = some (.data b) := by simp [effective,ok]

-- Exclude _test companions only from the support library view. A
-- single file entry bypasses both directory filters, even for tests.
-- Classify the *resolved* directory. An absolute spelling of an
-- import may contain '..' or refer to an alias of the runtime.
def under (path root : String) :=
  !root.isEmpty && (path == root || path.startsWith
    (if root.endsWith "/" then root else root ++ "/"))

inductive View where
  | entry
  | imported (installed : String) (direct : Option String)
  deriving DecidableEq

def View.support (dir : String) : View → Bool
  | .entry => false
  | .imported root direct => under dir root && direct != some dir

inductive Request where
  | single (dir file : String)
  | package (dir : String) (view : View)
  deriving DecidableEq

def names (support : Bool) (items : List String) :=
  ordered (items.filter (if support then ThorShipInput.support else sourceName)) (· ≤ ·)

def files : Request → ThorShipReads.Task (List Entry)
  | .single d f => ThorShipReads.bind (ThorShipInput.load d f) fun e => .done [e]
  | .package path view =>
    .ask (.binding path) fun
      | .resolved dir => .ask (.listing dir) fun
        | .members ns => ThorShipInput.collect (ThorShipInput.load dir) (names (view.support dir) ns)
        | _ => .fail
      | _ => .fail

theorem singleFile (x : Input) (d f b) :
    run (effective x) (files (.single d f)) = some [⟨d,f,b⟩] ↔
      effective x (.file d f) = some (.data b) := by
  simp [files,ThorShipReads.chain,run,Option.bind_eq_some_iff,ThorShipInput.bytes]

theorem eligible (support : Bool) (xs : List String) (n : String) :
    n ∈ names support xs ↔ n ∈ xs ∧ sourceName n ∧
      (support → ¬n.endsWith "_test.thor" ∧ ¬n.endsWith "_test.odin") := by
  unfold names
  rw [(reordered _ _).mem_iff,List.mem_filter]
  cases support <;> simp [ThorShipInput.support] <;> grind

theorem exactPackage {w : World} {path view xs}
    (loaded : run w (files (.package path view)) = some xs) :
    ∃ d ns, w (.binding path) = some (.resolved d) ∧ w (.listing d) = some (.members ns) ∧
      xs.map Entry.name = names (view.support d) ns ∧
      ∀ e, e ∈ xs ↔ e.dir = d ∧ e.name ∈ names (view.support d) ns ∧
        w (.file d e.name) = some (.data e.raw) := by
  unfold files at loaded
  simp only [run,Option.bind_eq_some_iff] at loaded
  obtain ⟨b,h,rest⟩ := loaded
  cases b <;> try contradiction
  rename_i d
  simp only [run,Option.bind_eq_some_iff] at rest
  obtain ⟨l,k,result⟩ := rest
  cases l <;> try contradiction
  rename_i ns
  rw [ThorShipInput.gather] at result
  refine ⟨d,ns,h,k,?_,?_⟩
  · generalize names (view.support d) ns = keys at *
    clear h k
    induction keys generalizing xs with
    | nil => simp at result; simp [result]
    | cons a keys ih =>
      simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at result
      obtain ⟨e,one,tail,more,rfl⟩ := result
      simp [(ThorShipInput.bytes.mp one).2.1,ih more]
  · intro e
    rw [ThorFrontPackage.image result]
    simp only [ThorShipInput.bytes]
    grind

-- A package traversal is complete if every fetched package was reached
-- and all successors were visited. The edges are computed from active
-- imports, never taken from the compiler's work queue. The work list
-- makes the order of first failure observable.
abbrev Imports := Entry → Option (List Request)
structure Walk where
  pending : List Request
  visited : List Request
  sources : List Entry

def initial (root : Request) : Walk := ⟨[root],[],[]⟩
def unseen (seen : List Entry) (incoming : List Entry) :=
  incoming.filter fun e => !(seen.map Entry.key).contains e.key

def advance (readImports : Imports) (s : Walk) : ThorShipReads.Task Walk :=
  match s.pending with
  | [] => .done s
  | q :: qs =>
    if q ∈ s.visited then .done {s with pending := qs}
    else ThorShipReads.bind (files q) fun entries =>
      let batch := unseen s.sources entries
      match batch.mapM readImports with
      | none => .fail
      | some imports => .done ⟨imports.flatten ++ qs,q::s.visited,s.sources ++ batch⟩

-- Frontiers may contain duplicates and cycles. A well-founded descent
-- counts unseen directories first, then queued revisits.
def remaining (all : List Request) (s : Walk) :=
  (all.filter (fun q => !s.visited.contains q)).length

theorem progress (w : World) (imports : Imports) (s t : Walk) (universeOf : List Request)
    (inside : ∀ q ∈ s.pending, q ∈ universeOf) (more : s.pending ≠ [])
    (ok : run w (advance imports s) = some t) :
    Prod.Lex (· < ·) (· < ·) (remaining universeOf t,t.pending.length)
      (remaining universeOf s,s.pending.length) := by
  cases eq : s.pending with
  | nil => contradiction
  | cons q qs =>
    have mem := inside q (by simp [eq])
    by_cases seen : q ∈ s.visited
    · simp [advance,eq,seen,run] at ok
      subst t
      apply Prod.Lex.right
      simp
    · simp only [advance,eq,seen,↓reduceIte,ThorShipReads.chain,Option.bind_eq_some_iff] at ok
      obtain ⟨entries,_,loaded⟩ := ok
      split at loaded
      · contradiction
      · simp only [run,Option.some.injEq] at loaded
        subst t
        apply Prod.Lex.left
        unfold remaining
        simp only [List.contains_cons,Bool.not_or]
        rw [← List.filter_filter]
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨q,by simp [mem,seen],by simp⟩

inductive Walked (w : World) (imports : Imports) (root : Request) : Walk → Prop where
  | start : Walked w imports root (initial root)
  | more {a b} : Walked w imports root a → a.pending ≠ [] →
      run w (advance imports a) = some b → Walked w imports root b

end Production.Physical
