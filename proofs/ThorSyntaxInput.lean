import ThorSyntaxPacket
import ThorSyntaxEvents
import ThorIndexCache

namespace ThorSyntaxInput
open ThorInput ThorFrontParse ThorIndexFrontend ThorFrontGrammar
open ThorFrontBytes
open ThorSyntaxPacket (Raw Arena assemble)
open ThorSyntaxCodec (Codec Exact encode decode roundtrip)
open ThorIndexCache (Request Fits Layer Digest ValidAction load)

theorem installed :
    (include_str "../frontend/parser/events.odin") = ThorSyntaxEvents.eventsOdin := by
  decide +kernel

-- Retain occurrence identity even when a wrapper has the same span as its
-- operand. A set of spans is insufficient to specify a list of children.
def direct (p i : Nat) (w : Wire) :=
  (w.zipIdx i).filterMap fun (r,j) => if r.parent == some p then some (j,r.span) else none

theorem concat (p i : Nat) (a b : Wire) :
    direct p i (a ++ b) = direct p i a ++ direct p (i+a.length) b := by
  simp [direct,List.zipIdx_append]

theorem keep (p i : Nat) (r : Row) (rs : Wire) :
    direct p i (r::rs) = if r.parent == some p then (i,r.span)::direct p (i+1) rs
      else direct p (i+1) rs := by
  cases h : r.parent == some p <;> simp only [direct,List.zipIdx_cons,List.filterMap_cons,h] <;> rfl

theorem ids (p : Nat) (w : Wire) :
    (direct p 0 w).map Prod.fst = children w p := by
  simp only [direct,children,List.map_filterMap]
  congr 1
  funext a
  simp

theorem skeleton (p i : Nat) {a b : Wire}
    (same : a.map ThorFrontOverlay.skeleton = b.map ThorFrontOverlay.skeleton) :
    direct p i a = direct p i b := by
  induction a generalizing b i with
  | nil => simp at same; rw [same]
  | cons r rs ih =>
    cases b with
    | nil => simp at same
    | cons s ss =>
      simp only [List.map_cons,List.cons.injEq] at same
      have fields := same.1
      simp only [ThorFrontOverlay.skeleton,Prod.mk.injEq] at fields
      rw [keep,keep,fields.1,fields.2.1,ih _ same.2]

-- Descendants of a later child cannot introduce direct children of p.
theorem deeper (p : Nat) (cs : List Tree) (i up : Nat) (before : p < up) (next : p < i) :
    direct p i (forest cs i up) = [] := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases c with
    | node r kids tags info =>
      rw [forest,concat,emit,keep]
      simp only [beq_iff_eq,Option.some.injEq,ite_eq_right (Nat.ne_of_gt before)]
      rw [deeper p kids _ i next (by omega),deeper p cs _ up before (by omega)]
      rfl
termination_by cs

def roots : List Tree → Nat → Nat → List (Nat × ThorIndexRoute.Span)
  | [],_,_ => []
  | c::cs,i,p => (i,c.span) :: roots cs (i+(emit c i (some p)).length) p

theorem exactChildren (cs : List Tree) (i p : Nat) (lt : p < i) :
    direct p i (forest cs i p) = roots cs i p := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [forest,concat,roots,ih _ (by omega)]
    cases c with
    | node r kids tags info =>
      rw [emit,keep,deeper p kids _ i lt (by omega)]
      simp [Tree.span]

theorem extents (cs : List Tree) (i p : Nat) :
    (roots cs i p).map Prod.snd = cs.map Tree.span := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp [roots,ih]

theorem nested (r : Row) (cs : List Tree) (tags info) (fs : List ThorFrontOverlay.Feature)
    (prior rest : Wire) (up : Option Nat)
    (left : direct prior.length 0 prior = [])
    (right : direct prior.length
      (prior.length + (emit (.node r cs tags info) prior.length up).length) rest = []) :
    direct prior.length 0 (ThorFrontOverlay.applyAll
      (prior ++ emit (.node r cs tags info) prior.length up ++ rest) fs) =
      (if up == some prior.length then [(prior.length,r.span)] else []) ++
      roots cs (prior.length+1) prior.length := by
  rw [skeleton _ _ (ThorFrontOverlay.stable _ _),concat,concat,left,List.length_append,
    Nat.zero_add,Nat.zero_add,right,emit,keep,exactChildren _ _ _ (by omega)]
  simp
  split <;> rfl


theorem spelling {cfg testing raw tags tokens}
    (prep : Prepared cfg testing raw tags (some tokens)) : Valid raw tokens := by
  cases prep with
  | keep head on lexed groups lines =>
    obtain ⟨_,within⟩ := fileOffset (fileSpan head)
    have spelling := lineRead lines
    rw [← groupRead groups] at spelling
    have cur : Cursor raw (raw.drop tags.offset) tags.offset [] := by
      refine ⟨raw.take tags.offset,?_,?_⟩
      · simp
      · simp [within]
    rw [← spelling]
    intro t member
    by_cases h : t.text = [59]
    · exact .inl h
    · exact .inr (continuedSpelling (joinValid (ThorFrontLex.valid cur (scanExact.mpr lexed))) member h)

-- The two cache layers store different data. A raw hit still has to
-- apply overlays and resolve links. An arena hit restores those results.
def layer {α} (c : Codec α) (build : Bytes → α) (view : α → Option Arena)
    (key : Request) (fits : Fits key) (bucket : Request → Nat) : Layer (Option Arena) :=
  ⟨key,fits,bucket,fun r => encode c (build r.source),fun bs => (decode c bs).map view⟩

theorem faithful {α} {c : Codec α} (ok : Exact c)
    (build : Bytes → α) (view : α → Option Arena)
    (key : Request) (fits : Fits key) (bucket : Request → Nat) :
    ThorIndexCache.Faithful (layer c build view key fits bucket) (view (build key.source)) := by
  intro x h
  simpa [layer,roundtrip ok] using h.symm

-- No caller supplies a successful parse or a stored answer.
def read (cfg : ThorPackage.Config) (testing forced : Bool) (name : String) (src : Bytes) :
    Option Raw := do
  let (_,some p) ← selectedFile cfg testing forced name src | none
  let d ← details src p
  return (p,d)

def routeCache (parse : Bytes → Option Raw) (key : Request) (fits : Fits key)
    (d : Digest) (bucket : Request → Nat) (enable arena : Bool) (actions : List ThorIndexCache.Action) :=
  let cold := fun bs => (parse bs).map assemble
  load d enable arena
    (layer (ThorSyntaxCodec.optional ThorSyntaxPacket.normalized) cold id key fits bucket)
    (layer (ThorSyntaxCodec.optional ThorSyntaxPacket.source) parse (Option.map assemble) key fits bucket)
    actions (cold key.source)

theorem anyHistory (parse : Bytes → Option Raw) (key : Request) (fits : Fits key)
    (d : Digest) (bucket : Request → Nat) (enable arena : Bool)
    {actions} (ok : ∀ a ∈ actions, ValidAction a) :
    routeCache parse key fits d bucket enable arena actions = (parse key.source).map assemble := by
  exact ThorIndexCache.transparent d enable arena _ _ ok _
    (faithful (ThorSyntaxCodec.maybe ThorSyntaxPacket.normalizedExact) _ id key fits bucket)
    (faithful (ThorSyntaxCodec.maybe ThorSyntaxPacket.rawExact) _ _ key fits bucket)

theorem fromGrammar {cfg testing forced name key tags p observed} (fits : Fits key)
    (syntaxTree : FileEvidence SourceEntry cfg testing forced name key.source tags (some p))
    (pos : PositionEvidence key.source p observed)
    (d : Digest) (bucket : Request → Nat) (enable arena : Bool)
    {actions} (ok : ∀ a ∈ actions, ValidAction a) :
    routeCache (read cfg testing forced name) key fits d bucket enable arena actions =
      some (assemble (p,observed)) ∧ ThorFrontRoles.Ordered (ThorFrontResolve.rows p.input) := by
  have selected := selectionFromGrammar syntaxTree
  rw [anyHistory _ _ _ _ _ _ _ ok]
  constructor
  · simp [read,selected,ThorFrontGrammar.positionsExact.mpr pos]
  · apply fileOrdered (name := name) (forced := forced) (raw := key.source)
    unfold selectedFile at selected
    simp only [bind,Option.bind_eq_some_iff] at selected
    obtain ⟨head,_,selected⟩ := selected
    cases h : head.active <;> simp [h,Option.bind_eq_some_iff] at selected
    exact selected.1

-- Invert the complete executable local reader on every path, including
-- hits. Malformed or inactive inputs cannot acquire a cached syntax tree.
theorem characterization (cfg testing forced name key) (fits : Fits key)
    (d : Digest) (bucket : Request → Nat) (enable arena : Bool)
    {actions} (ok : ∀ a ∈ actions, ValidAction a) (a : Arena) :
    routeCache (read cfg testing forced name) key fits d bucket enable arena actions = some a ↔
      ∃ tags p observed, FileEvidence LocalRead cfg testing forced name key.source tags (some p) ∧
        PositionEvidence key.source p observed ∧ assemble (p,observed) = a := by
  rw [anyHistory _ _ _ _ _ _ _ ok]
  constructor
  · intro h
    obtain ⟨x,r,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨pair,hp,next⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨tags,p⟩ := pair
    cases p with
    | none => contradiction
    | some p =>
      obtain ⟨m,hm,e⟩ := Option.bind_eq_some_iff.mp next
      cases Option.some.inj e
      exact ⟨_,_,_,selectionExact.mp hp,ThorFrontGrammar.positionsExact.mp hm,eq⟩
  · rintro ⟨tags,p,observed,tree,pos,rfl⟩
    simp [read,selectionExact.mpr tree,ThorFrontGrammar.positionsExact.mpr pos]

end ThorSyntaxInput
