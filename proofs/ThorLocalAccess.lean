import ThorLocalTyping

/- Core 8.1d. A path denotes access through a particular binding. It does
   not label an allocation globally. Separate storage copied inline from
   the references carried by that copy. -/
namespace ThorLocalAccess
open ThorInput (Token Bytes word)
open ThorFrontParse ThorFrontGrammar ThorLocalSource ThorLocalTyping
open ThorFrontInfer (Ty underlying)

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

-- Inspect this declaration's own replacement edits. Cleanup markers
-- remove a token, and edits in initializer subtrees do not bind a name.
def frozen (it : Item) : Bool :=
  match it.tree with
  | .node _ _ _ details => details.edits.any (fun e => e.2.2 == "=")

def immutable (sep : Option Token) := sep.any (fun t => t.text == word ">")

theorem marker (g ty sep vs last) :
    frozen (record g ty sep vs last) = immutable sep := by
  cases sep with
  | none => simp [frozen,record,immutable,List.any_map,Function.comp_def]
  | some t =>
    by_cases h : t.text = word ">" <;>
      simp [frozen,record,immutable,List.any_map,Function.comp_def,h]
    rw [beq_eq_false_iff_ne.mpr h]
    simp

-- Indices stand for every possible element. An entry update demands a
-- writable map header. A slice view retains the route to its backing.
inductive Step where
  | field (name : String)
  | fixed
  | entry
  | slice
  | pointer
  | dynamic
  deriving Repr, DecidableEq

abbrev Path := List Step

def follows : Step → Bool
  | .pointer | .dynamic | .entry => false
  | _ => true

def inlineStep : Step → Bool
  | .field _ | .fixed => true
  | _ => false

-- A replacement uses an exact path. A statically unknown destination
-- instead keeps both alternatives. A detached outer allocation (clone)
-- copies each element inline, retaining its nested references.
inductive Flow where
  | fresh
  | protect (source : Flow)
  | select (step : Step) (source : Flow)
  | copy (source : Flow)
  | view (via : Step) (source : Flow)
  | clone (outer via : Step) (source : Flow)
  | join (left right : Flow)
  | replace (dest : Path) (old incoming : Flow)
  deriving Repr, DecidableEq

def blocked : Flow → Path → Bool
  | .fresh, _ => false
  | .protect f, p => p.all follows || blocked f p
  | .select s f, p => blocked f (s::p)
  | .copy f, p => !p.all inlineStep && blocked f p
  | .view via f, .slice::p => blocked f (via::p)
  | .view .., _ => false
  | .clone outer via f, s::p => s == outer && !p.all inlineStep && blocked f (via::p)
  | .clone .., [] => false
  | .join l r, p => blocked l p || blocked r p
  | .replace dst old incoming, p =>
    if dst.isPrefixOf p then blocked incoming (p.drop dst.length) else blocked old p

-- Independent path rules. Reach stops at native reference boundaries.
-- A map update separately requires access to the header. A shallow copy detaches exactly its inline storage.
def Reach (p : Path) := Step.pointer ∉ p ∧ Step.dynamic ∉ p ∧ Step.entry ∉ p
def Shared (p : Path) := Step.slice ∈ p ∨ Step.pointer ∈ p ∨ Step.dynamic ∈ p ∨ Step.entry ∈ p

inductive Restricted : Flow → Path → Prop where
  | bound : Reach p → Restricted (.protect f) p
  | retained : Restricted f p → Restricted (.protect f) p
  | field : Restricted f (s::p) → Restricted (.select s f) p
  | borrowed : Shared p → Restricted f p → Restricted (.copy f) p
  | view : Restricted f (via::p) → Restricted (.view via f) (.slice::p)
  | clone : Shared p → Restricted f (via::p) → Restricted (.clone outer via f) (outer::p)
  | left : Restricted f p → Restricted (.join f g) p
  | right : Restricted g p → Restricted (.join f g) p
  | outside : ¬ dst <+: p → Restricted old p → Restricted (.replace dst old new) p
  | inside : Restricted new p → Restricted (.replace dst old new) (dst ++ p)

theorem reach (p : Path) : p.all follows = true ↔ Reach p := by
  induction p with
  | nil => simp [Reach]
  | cons s p ih => cases s <;> simp [follows,ih,Reach] at *

theorem shared (p : Path) : p.all inlineStep = false ↔ Shared p := by
  induction p with
  | nil => simp [Shared]
  | cons s p ih => cases s <;> simp [inlineStep,Shared] at * <;> assumption

theorem exactPath (f p) : blocked f p = true ↔ Restricted f p := by
  induction f generalizing p with
  | fresh => exact ⟨by simp [blocked],fun h => by cases h⟩
  | protect f ih =>
    rw [blocked,Bool.or_eq_true,reach,ih]
    exact ⟨Or.rec Restricted.bound Restricted.retained,fun h => by
      cases h with
      | bound h => exact .inl h
      | retained h => exact .inr h⟩
  | select s f ih =>
    rw [blocked,ih]
    exact ⟨Restricted.field,fun h => by cases h; assumption⟩
  | copy f ih =>
    simp only [blocked,Bool.and_eq_true,Bool.not_eq_true',shared,ih]
    exact ⟨fun h => .borrowed h.1 h.2,fun h => by cases h; constructor <;> assumption⟩
  | view via f ih =>
    constructor
    · cases p with
      | nil => simp [blocked]
      | cons s p =>
        cases s <;> simp only [blocked,Bool.false_eq_true,false_implies]
        exact fun h => .view ((ih _).mp h)
    · intro h
      cases h with
      | view h => rw [blocked]; exact (ih _).mpr h
  | clone outer via f ih =>
    constructor
    · cases p with
      | nil => simp [blocked]
      | cons s p =>
        simp only [blocked,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',shared,ih]
        rintro ⟨⟨rfl,a⟩,b⟩
        exact .clone a b
    · intro h
      cases h with
      | clone a b => simp [blocked,(shared _).mpr a,(ih _).mpr b]
  | join l r il ir =>
    rw [blocked,Bool.or_eq_true,il,ir]
    exact ⟨Or.rec Restricted.left Restricted.right,fun h => by
      cases h with
      | left h => exact .inl h
      | right h => exact .inr h⟩
  | replace dst old new io inew =>
    simp only [blocked,List.isPrefixOf_iff_prefix]
    constructor
    · split
      · rename_i h
        obtain ⟨q,rfl⟩ := h
        simp only [List.drop_left,inew]
        exact Restricted.inside
      · exact fun h => .outside (by assumption) ((io _).mp h)
    · intro h
      cases h with
      | outside ne h => simp [ne,io,h]
      | inside h => simp [inew,h]


def projectPath (f : Flow) : Path → Flow
  | [] => f
  | s::p => projectPath (.select s f) p

theorem along (f p q) : blocked (projectPath f p) q = blocked f (p ++ q) := by
  induction p generalizing f with
  | nil => rfl
  | cons s p ih => rw [projectPath,ih,blocked,List.cons_append]

-- Any number of projected aliases, reborrows, copies, shallow outer
-- clones, captures and control-flow joins. The relation follows just
-- one surviving origin, independent of the number of other sources.
inductive Carries : Flow → Path → Flow → Path → Prop where
  | start : Carries f p f p
  | focus : Carries f p g (a ++ q) → Carries f p (projectPath g a) q
  | freeze : Carries f p g q → Carries f p (.protect g) q
  | copy : Shared q → Carries f p g q → Carries f p (.copy g) q
  | view : Carries f p g (via::q) → Carries f p (.view via g) (.slice::q)
  | clone : Shared q → Carries f p g (via::q) → Carries f p (.clone outer via g) (outer::q)
  | left : Carries f p g q → Carries f p (.join g other) q
  | right : Carries f p g q → Carries f p (.join other g) q
  | outside : ¬ dst <+: q → Carries f p g q → Carries f p (.replace dst g new) q
  | inside : Carries f p g q → Carries f p (.replace dst old g) (dst ++ q)

theorem through {f p g q} (chain : Carries f p g q) (h : Restricted f p) : Restricted g q := by
  induction chain with
  | start => exact h
  | focus _ ih => rw [← exactPath,along]; exact (exactPath _ _).mpr (ih h)
  | freeze _ ih => exact .retained (ih h)
  | copy ref _ ih => exact .borrowed ref (ih h)
  | view _ ih => exact .view (ih h)
  | clone ref _ ih => exact .clone ref (ih h)
  | left _ ih => exact .left (ih h)
  | right _ ih => exact .right (ih h)
  | outside ne _ ih => exact .outside ne (ih h)
  | inside _ ih => exact .inside (ih h)

theorem detached {p} (inline : ¬ Shared p) (f) : blocked (.copy f) p = false := by
  rw [← Bool.not_eq_true,exactPath]
  intro h
  cases h with | borrowed ref => exact inline ref

theorem shallow {p} (boundary : ¬ Reach p) (f) :
    blocked (.protect f) p = blocked f p := by
  have off := Bool.eq_false_iff.mpr (fun a => boundary ((reach _).mp a))
  simp [blocked,off]

theorem independentPointee (q f) :
    blocked (.protect f) (.pointer::q) = blocked f (.pointer::q) :=
  shallow (by simp [Reach]) _

theorem independentStorage (f : Flow) (p : Path) :
    blocked (.replace p f .fresh) p = false := by simp [blocked]

theorem sibling {dst p : Path} (separate : ¬ dst <+: p) (f new) :
    blocked (.replace dst f new) p = blocked f p := by
  simp [blocked,List.isPrefixOf_iff_prefix,separate]

-- Typed access. Resolve an index from the selected type, never from a
-- proposed storage policy. A layout supplies the types of direct fields.
-- Promoted fields have already been expanded to their component path.
abbrev LayoutOf := Ty → String → Option Ty

inductive Part where
  | member (name : String)
  | index
  | deref
  deriving DecidableEq, Repr

def route (layout : LayoutOf) (t : Ty) (part : Part) : Option (Step × Ty) :=
  match underlying t,part with
  | .wrap "^" u, .deref => some (.pointer,u)
  | .wrap "[]" u, .index => some (.slice,u)
  | .wrap "[dynamic]" u, .index => some (.dynamic,u)
  | .wrap k u, .index => if (arrayLength k).isSome then some (.fixed,u) else none
  | .mapOf _ u, .index => some (.entry,u)
  | u@(.record ..), .member x => (layout u x).map (fun ty => (.field x,ty))
  | _,_ => none

def locate (layout : LayoutOf) (ty : Ty) : List Part → Option (Path × Ty)
  | [] => some ([],ty)
  | part::parts => do
    let (step,t) ← route layout ty part
    let (tail,u) ← locate layout t parts
    return (step::tail,u)

inductive Located (layout : LayoutOf) : Ty → List Part → Path → Ty → Prop where
  | root : Located layout t [] [] t
  | next : route layout t a = some (k,u) → Located layout u rest p v →
      Located layout t (a::rest) (k::p) v

theorem location {l t as' p u} :
    locate l t as' = some (p,u) ↔ Located l t as' p u := by
  induction as' generalizing p t with
  | nil =>
    simp only [locate,Option.some.injEq,Prod.mk.injEq]
    exact ⟨by rintro ⟨rfl,rfl⟩; exact .root,fun h => by cases h; simp⟩
  | cons a rest ih =>
    simp only [locate,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
    constructor
    · rintro ⟨⟨s,v⟩,r,⟨q,w⟩,k,eq⟩
      cases eq
      exact .next r (ih.mp k)
    · intro h
      cases h with | next r k => exact ⟨_,r,_,ih.mpr k,rfl⟩

structure Cell where
  ty : Ty
  flow : Flow
  deriving Repr, DecidableEq

def isSlice (ty : Ty) := match underlying ty with
  | .wrap "[]" _ => true
  | _ => false

-- A direct mutable slice binding already demands an element grant,
-- even before any writes. Inline aggregate fields can instead retain
-- restricted references, which are checked when used.
def canBind (lock : Bool) (t : Ty) (f : Flow) :=
  lock || !isSlice t || !blocked f [.slice]

def bound (lock : Bool) (f : Flow) : Flow :=
  if lock then .protect (.copy f) else .copy f

theorem mutableAlias {t f} (slice : isSlice t = true) :
    canBind false t f = true ↔ ¬ Restricted f [.slice] := by
  simp [canBind,slice,← exactPath]

theorem retainsBorrow {p f} (ref : Shared p) (protectedPath : Restricted f p) (lock) :
    Restricted (bound lock f) p := by
  cases lock
  · exact .borrowed ref protectedPath
  · exact .retained (.borrowed ref protectedPath)

-- A header update via m[k] also needs write access to m. A value read
-- from a map inherits its own existing restrictions, not map constness.
def headerOK (f : Flow) : Path → Bool
  | [] => true
  | [ .entry ] => !blocked f []
  | s::tail => headerOK (.select s f) tail

def writable (f : Flow) (p : Path) := !blocked f p && headerOK f p

inductive UseKind where
  | read | discard | write | address | writableIteration | rawData | mutableArg | readOnlyArg
  deriving Repr, DecidableEq

def demand (t : Ty) : UseKind → Option Path
  | .read | .discard | .readOnlyArg => none
  | .write | .address => some []
  | .writableIteration | .rawData | .mutableArg =>
    match underlying t with
    | .wrap "[]" _ => some [.slice]
    | .wrap "[dynamic]" _ => some [.dynamic]
    | .wrap "^" _ => some [.pointer]
    | _ => some [.fixed]

def allows (l : LayoutOf) (c : Cell) (parts : List Part) (use : UseKind) : Bool :=
  match locate l c.ty parts with
  | none => false
  | some (p,t) => match demand t use with
    | none => true
    | some q => writable c.flow (p ++ q)

theorem allowed {l c parts use p t q}
    (loc : Located l c.ty parts p t) (need : demand t use = some q)
    (ok : allows l c parts use = true) :
    ¬ Restricted c.flow (p ++ q) ∧ headerOK c.flow (p ++ q) = true := by
  simp only [allows,location.mpr loc,need,writable,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true] at ok
  exact ⟨fun h => ok.1 ((exactPath _ _).mpr h),ok.2⟩


-- The store is keyed by declaration identity, not spelling. References
-- captured before shadowing keep the original site. There is no default
-- writable permission for a missing or differently typed site.
abbrev Store := List (Site × Cell)

def lookupCell (s : Scope) (store : Store) (name : String) : Option Cell := do
  let (site,.values [ty]) ← resolve s name | none
  let c ← store.lookup site
  guard (c.ty == ty)
  return c

def useName (l : LayoutOf) (s : Scope) (store : Store) (name : String)
    (parts : List Part) (use : UseKind) :=
  (lookupCell s store name).any fun cell => allows l cell parts use

-- Keep result slots aligned with blanks. Missing or extra results are
-- errors, even when the destination is discarded.
def pack (unit : UnitId) (lock : Bool) : List Slot → List Flow → Option Store
  | [], [] => some []
  | ((x,i),t)::xs, f::fs => do
    let rest ← pack unit lock xs fs
    if x == "_" then return rest
    guard (canBind lock t f)
    return ((unit,i),⟨t,bound lock f⟩)::rest
  | _, _ => none

inductive Packed (unit : UnitId) (lock : Bool) : List Slot → List Flow → Store → Prop where
  | nil : Packed unit lock [] [] []
  | skip : Packed unit lock xs fs tail → Packed unit lock ((("_",i),t)::xs) (f::fs) tail
  | keep : x ≠ "_" → (lock = false → isSlice t = true → ¬ Restricted f [.slice]) →
      Packed unit lock xs fs tail →
      Packed unit lock (((x,i),t)::xs) (f::fs) (((unit,i),⟨t,bound lock f⟩)::tail)

theorem bindingTest (lock t f) :
    canBind lock t f = true ↔ (lock = false → isSlice t = true → ¬ Restricted f [.slice]) := by
  cases lock <;> cases h : isSlice t <;> simp [canBind,h,← exactPath]

theorem packing {unit lock slots inputs store} :
    pack unit lock slots inputs = some store ↔ Packed unit lock slots inputs store := by
  induction slots generalizing inputs store with
  | nil =>
    cases inputs with
    | nil => exact ⟨by simp [pack]; rintro rfl; exact .nil,fun h => by cases h; rfl⟩
    | cons => exact ⟨by simp [pack],fun h => by cases h⟩
  | cons slot xs ih =>
    obtain ⟨⟨name,pos⟩,ty⟩ := slot
    cases inputs with
    | nil => exact ⟨by simp [pack],fun h => by cases h⟩
    | cons f fs =>
      by_cases blank : name = "_"
      · subst name
        simp only [pack,bind,Option.bind_eq_some_iff,beq_self_eq_true,ite_true,
          Option.pure_def,Option.some.injEq,ih,exists_eq_right]
        constructor
        · exact Packed.skip
        · intro h
          cases h with
          | skip tail => exact tail
          | keep ne => contradiction
      · simp only [pack,bind,Option.bind_eq_some_iff,beq_eq_false_iff_ne.mpr blank,
          Bool.false_eq_true,ite_false,Option.pure_def,Option.some.injEq,ih,guard]
        constructor
        · rintro ⟨tail,rest,_,ok,rfl⟩
          split at ok <;> simp_all only [reduceCtorEq,bindingTest]
          exact .keep blank (by assumption) rest
        · intro h
          cases h with
          | skip => contradiction
          | keep ne ok tail =>
            exact ⟨_,tail,(),by simp [bindingTest]; exact ok,rfl⟩

theorem included {unit lock slots inputs store x pos ty}
    (h : Packed unit lock slots inputs store) (slot : ((x,pos),ty) ∈ slots) (keep : x ≠ "_") :
    ∃ f, ((unit,pos),⟨ty,bound lock f⟩) ∈ store := by
  induction h with
  | nil => contradiction
  | skip _ ih =>
    rcases List.mem_cons.mp slot with eq | mem
    · cases eq; contradiction
    · exact ih mem
  | keep _ _ _ ih =>
    rcases List.mem_cons.mp slot with eq | mem
    · cases eq; exact ⟨_,List.mem_cons_self⟩
    · obtain ⟨f,h⟩ := ih mem
      exact ⟨f,List.mem_cons_of_mem _ h⟩

theorem sites {unit lock slots inputs store} (h : Packed unit lock slots inputs store) :
    store.map Prod.fst = (additions unit slots).map (fun pair => pair.2.1) := by
  induction h with
  | nil => rfl
  | skip _ ih => simpa [additions] using ih
  | keep ne _ _ ih => simp [additions,ne,localSymbol] at ih ⊢; exact ih

theorem firstCell {key c store} (nd : (List.map Prod.fst (store : Store)).Nodup)
    (mem : (key,c) ∈ store) (tail : Store) :
    (store ++ tail).lookup key = some c := by
  induction store with
  | nil => contradiction
  | cons item store ih =>
    obtain ⟨k,v⟩ := item
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with eq | rest
    · cases eq; simp
    · have diff : key ≠ k := fun h => ne (h ▸ List.mem_map.mpr ⟨_,rest,rfl⟩)
      simp only [List.cons_append,List.lookup_cons,beq_eq_false_iff_ne.mpr diff]
      exact ih nd' rest

theorem selected {unit lock slots inputs store x pos ty out s}
    (h : Packed unit lock slots inputs store) (nd : (store.map Prod.fst).Nodup)
    (frame : Installs s slots out) (same : unit = s.unit)
    (slot : ((x,pos),ty) ∈ slots) (keep : x ≠ "_") (tail) :
    ∃ f, lookupCell out (store ++ tail) x = some ⟨ty,bound lock f⟩ := by
  subst unit
  obtain ⟨f,mem⟩ := included h slot keep
  refine ⟨f,?_⟩
  have found := (installed frame slot keep).1
  simp [lookupCell,found,localSymbol,firstCell nd mem tail,guard]


-- Use the same operand projection as 8.1c. Indices by value do not
-- depend on which scalar index is chosen. Implicit pointer projections
-- must first be expanded by the enclosing resolver.
def place : Expr → Option (String × List Part)
  | .ref (x,_) => some (x,[])
  | .form (.op "Paren" _ _) [e] => place e
  | .form (.op "Deref" _ _) [e] => do
    let (x,p) ← place e
    return (x,p ++ [.deref])
  | .form (.op "Index" _ _) [e,_] => do
    let (x,p) ← place e
    return (x,p ++ [.index])
  | .form (.field (name,_)) [e] => do
    let (x,p) ← place e
    return (x,p ++ [.member name])
  | _ => none

def permits (l : LayoutOf) (s : Scope) (st : Store) (target : Tree) (use : UseKind) :=
  (place (operand target)).any fun (x,ps) => useName l s st x ps use

def capture (l : LayoutOf) (s : Scope) (st : Store) (name : String) (ps : List Part) :
    Option Cell := do
  let c ← lookupCell s st name
  let (p,t) ← locate l c.ty ps
  return ⟨t,projectPath c.flow p⟩

-- Additional result summaries are supplied for non-place operands
-- (e.g. ordered results of a call). Never consult them for a local
-- place, even if its storage information is missing.
abbrev Summaries := Expr → Option (List Flow)

def sources (l : LayoutOf) (s : Scope) (st : Store) (other : Summaries)
    (e : Expr) : Option (List Flow) :=
  match place e with
  | some (x,ps) => do
    let c ← capture l s st x ps
    return [c.flow]
  | none => match e with
    | .form (.op "Literal" _ _) _ => some [.fresh]
    | _ => other e

def rhs (l : LayoutOf) (s : Scope) (st : Store) (other : Summaries)
    (p : Parts) : Option (List Flow) := do
  if p.initializers.isEmpty then return List.replicate p.ids.length .fresh
  let lists ← p.initializers.mapM (sources l s st other)
  let flows := lists.flatten
  -- The second optional map-lookup output is an independent bool.
  if let [e] := p.initializers then
    if p.ids.length == 2 && flows.length == 1 && (place e).isSome then
      return flows ++ [.fresh]
  return flows

theorem placeSource {l s st x ps c p t e}
    (path : place e = some (x,ps)) (cell : lookupCell s st x = some c)
    (atPath : Located l c.ty ps p t) (other) :
    sources l s st other e = some [projectPath c.flow p] := by
  simp [sources,path,capture,cell,location.mpr atPath]

theorem captureView {l s st x ps c p t} (cell : lookupCell s st x = some c)
    (atPath : Located l c.ty ps p t) (q) (h : Restricted c.flow (p ++ q)) :
    ∃ v, capture l s st x ps = some v ∧ Restricted v.flow q := by
  refine ⟨⟨t,projectPath c.flow p⟩,by simp [capture,cell,location.mpr atPath],?_⟩
  exact through (.focus .start) h

-- Successful declarations install their bindings atomically. Failures
-- cannot return a partially extended scope or a partially written store.
def admit (ops : Operators) (a : Accepts) (l : LayoutOf) (s : Scope) (st : Store)
    (other : Summaries) (it : Item) : Option (Observation × Store) := do
  let o ← onTree ops a s it
  let fs ← rhs l s st other (parts it.tree)
  let batch ← pack s.unit (frozen it) o.slots fs
  guard (batch.map Prod.fst).Nodup
  return (o,batch)

structure Admitted (ops : Operators) (a : Accepts) (l : LayoutOf) (s : Scope) (st : Store)
    (other : Summaries) (p : Parts) (lock : Bool) (o : Observation) (batch : Store) : Prop where
  typed : Checks ops a s p o
  origins : ∃ inputs, rhs l s st other p = some inputs ∧ Packed s.unit lock o.slots inputs batch
  unique : (batch.map Prod.fst).Nodup

theorem admitExact {ops a l s st other it o batch} :
    admit ops a l s st other it = some (o,batch) ↔
      Admitted ops a l s st other (parts it.tree) (frozen it) o batch := by
  simp only [admit,onTree,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    exactCheck,packing,guard]
  constructor
  · rintro ⟨v,checks,fs,source,bs,values,_,good,eq⟩
    cases eq
    split at good
    · exact ⟨checks,⟨_,source,values⟩,by assumption⟩
    · contradiction
  · rintro ⟨checks,⟨fs,source,values⟩,nd⟩
    exact ⟨_,checks,_,source,_,values,(),by simp [nd],rfl⟩

def readLocal (ops : Operators) (a : Accepts) (l : LayoutOf) (s : Scope) (st : Store)
    (other : Summaries) (raw : Bytes) (skip n : Nat) (flag : Bool) :=
  (atSource raw skip (n+1) flag).bind fun pair => admit ops a l s st other pair.1

-- Exact source criterion for all names in a typed parallel declaration,
-- regardless of separator spelling, operand count or surrounding frame.
theorem fromSource {raw start before ts t tail}
    (src : Source raw start (before ++ (ts ++ t::tail))) (written : Written ts) (stop : Stop t)
    (ops a l s st other) :
    ∃ g ty sep vs last, Declaration {} ts (record g ty sep vs last) sep ∧
      Anchored raw (record g ty sep vs last).tree ∧
      ∀ n flag o batch, readLocal ops a l s st other raw before.length n flag = some (o,batch) ↔
        Admitted ops a l s st other (sourceParts g ty vs) (immutable sep) o batch := by
  obtain ⟨g,ty,sep,vs,last,decl,anch,rd⟩ := ThorLocalTyping.fromSource src written stop ops a s
  refine ⟨g,ty,sep,vs,last,decl,anch,?_⟩
  intro n flag o batch
  rw [readLocal,(rd n flag).1,Option.bind_some,admitExact,partition,marker]

theorem binding {ops a l s st other p lock o batch x pos t}
    (h : Admitted ops a l s st other p lock o batch)
    (slot : ((x,pos),t) ∈ o.slots) (keep : x ≠ "_") :
    ∃ f, lookupCell o.after (batch ++ st) x = some ⟨t,bound lock f⟩ := by
  obtain ⟨_,_,packed⟩ := h.origins
  exact selected packed h.unique h.typed.installed rfl slot keep st

theorem immutableSlot {ops a l s st other p o batch x pos t}
    (h : Admitted ops a l s st other p true o batch)
    (slot : ((x,pos),t) ∈ o.slots) (keep : x ≠ "_") :
    ∃ c, lookupCell o.after (batch ++ st) x = some c ∧ c.ty = t ∧
      ∀ q, Reach q → Restricted c.flow q := by
  obtain ⟨f,cell⟩ := binding h slot keep
  exact ⟨_,cell,rfl,fun _ r => .bound r⟩

theorem noWrite {ops a l s st other p o batch x pos t target ps use dest u q}
    (h : Admitted ops a l s st other p true o batch)
    (slot : ((x,pos),t) ∈ o.slots) (keep : x ≠ "_")
    (path : place (operand target) = some (x,ps))
    (atPath : Located l t ps dest u) (need : demand u use = some q)
    (within : Reach (dest ++ q)) :
    permits l o.after (batch ++ st) target use = false := by
  obtain ⟨c,cell,rfl,protect⟩ := immutableSlot h slot keep
  simp only [permits,path,Option.any_some,useName,cell]
  rw [← Bool.not_eq_true]
  exact fun ok => (allowed atPath need ok).1 (protect _ within)

theorem direct {ops a l s st other p o batch token t}
    (h : Admitted ops a l s st other p true o batch)
    (slot : ((txt token,token.pos),t) ∈ o.slots) (keep : txt token ≠ "_") :
    permits l o.after (batch ++ st) (nameTree token) .write = false ∧
    permits l o.after (batch ++ st) (nameTree token) .address = false := by
  constructor <;> exact noWrite h slot keep rfl .root (q := []) rfl (by simp [Reach])

theorem noAliasWrite {c : Cell} {l ps dest t use q f p}
    (chain : Carries f p c.flow (dest ++ q)) (origin : Restricted f p)
    (path : Located l c.ty ps dest t) (need : demand t use = some q) :
    allows l c ps use = false := by
  rw [← Bool.not_eq_true]
  exact fun ok => (allowed path need ok).1 (through chain origin)


theorem mapHeader (f p) :
    headerOK f (p ++ [.entry]) = !blocked f p := by
  induction p generalizing f with
  | nil => rfl
  | cons s p ih =>
    rw [List.cons_append]
    have next {q : Path} (ne : q ≠ []) : headerOK f (s::q) = headerOK (.select s f) q := by
      cases q with
      | nil => contradiction
      | cons => cases s <;> rfl
    rw [next (by simp),ih,blocked]

theorem noEntryWrite {l c ps p t} (loc : Located l c.ty ps (p ++ [.entry]) t)
    (h : Restricted c.flow p) : allows l c ps .write = false := by
  rw [← Bool.not_eq_true]
  intro ok
  have header := (allowed loc (q := []) rfl ok).2
  simp [mapHeader,(exactPath _ _).mpr h] at header

-- Source-level declaration followed by any number of captures and
-- transfers. In particular, the name of a later shadow is irrelevant.
theorem captured {ops a l s st other p o batch x pos t ps dest u q}
    (h : Admitted ops a l s st other p true o batch)
    (slot : ((x,pos),t) ∈ o.slots) (keep : x ≠ "_")
    (atPath : Located l t ps dest u) (within : Reach (dest ++ q)) :
    ∃ v, capture l o.after (batch ++ st) x ps = some v ∧
      ∀ (alias : Cell) parts path ty use extra,
        Carries v.flow q alias.flow (path ++ extra) →
        Located l alias.ty parts path ty → demand ty use = some extra →
        allows l alias parts use = false := by
  obtain ⟨c,cell,rfl,protect⟩ := immutableSlot h slot keep
  obtain ⟨v,hit,restricted⟩ := captureView cell atPath q (protect _ within)
  exact ⟨_,hit,fun _ _ _ _ _ _ chain loc need => noAliasWrite chain restricted loc need⟩

-- Only a definite root or named field replaces one precise header.
-- Paths summarized over many elements cannot clear the old permission.
def precise (p : Path) := p.all (fun s => match s with | .field _ => true | _ => false)

def update (dst : Path) (old incoming : Flow) : Flow :=
  let next := Flow.replace dst old (.copy incoming)
  if precise dst then next else .join old next

def assignAt (l : LayoutOf) (c : Cell) (ps : List Part) (incoming : Flow) : Option Cell := do
  let (p,t) ← locate l c.ty ps
  if writable c.flow p && canBind false t incoming then
    return ⟨c.ty,update p c.flow incoming⟩
  else none

theorem storeExact {l c ps incoming p t out} (loc : Located l c.ty ps p t) :
    assignAt l c ps incoming = some out ↔
      ¬ Restricted c.flow p ∧ headerOK c.flow p = true ∧
      (isSlice t = true → ¬ Restricted incoming [.slice]) ∧
      out = ⟨c.ty,update p c.flow incoming⟩ := by
  simp only [assignAt,location.mpr loc,bind,Option.bind_some,Option.pure_def]
  split
  · rename_i ok
    simp only [Bool.and_eq_true,writable,Bool.not_eq_true',← Bool.not_eq_true,exactPath,
      bindingTest,true_implies] at ok
    exact ⟨fun h => ⟨ok.1.1,ok.1.2,ok.2,(Option.some.inj h).symm⟩,fun h => congrArg some h.2.2.2.symm⟩
  · rename_i no
    simp only [Bool.and_eq_true,writable,Bool.not_eq_true',← Bool.not_eq_true,exactPath,
      bindingTest,true_implies] at no
    exact ⟨by simp,fun h => (no ⟨⟨h.1,h.2.1⟩,h.2.2.1⟩).elim⟩

theorem replacement {d p} (exactDest : precise d = true) (old incoming) :
    blocked (update d old incoming) (d ++ p) = blocked (.copy incoming) p := by
  simp [update,exactDest,blocked]

theorem distinctField {d p} (diff : ¬ d <+: p) (old incoming) :
    blocked (update d old incoming) p = blocked old p := by
  unfold update
  split <;> simp only [blocked,List.isPrefixOf_iff_prefix,diff,ite_false,Bool.or_self]

theorem uncertain {d p old incoming} (multi : precise d = false)
    (r : Restricted old p) : Restricted (update d old incoming) p := by
  simp only [update,multi,Bool.false_eq_true,ite_false]
  exact .left r

theorem eitherBranch (left right p) :
    blocked (.join left right) p = false ↔
      ¬ Restricted left p ∧ ¬ Restricted right p := by
  simp [← exactPath,blocked]

-- Lifetime identities are supplied by the enclosing scope semantics.
-- Activations include loop re-entry. A static scope has one lifetime
-- across all visits. The log contains introductions, never mere visits.
inductive Life where
  | activation (id : Nat)
  | persistent
  deriving Repr, DecidableEq

abbrev Ledger := List (Life × Site)
def keys (life : Life) (store : Store) : Ledger := store.map (fun entry => (life,entry.1))

def introduce (life : Life) (store : Store) (past : Ledger) : Option Ledger :=
  let allKeys := keys life store ++ past
  if allKeys.Nodup then some allKeys else none

theorem once {ops a l s st other p lock o batch life past after x i t}
    (h : Admitted ops a l s st other p lock o batch)
    (slot : ((x,i),t) ∈ o.slots) (keep : x ≠ "_")
    (ok : introduce life batch past = some after) :
    (life,s.unit,i) ∉ past ∧ after.count (life,s.unit,i) = 1 := by
  obtain ⟨_,_,packed⟩ := h.origins
  obtain ⟨f,mem⟩ := included packed slot keep
  have hit : (life,s.unit,i) ∈ keys life batch := List.mem_map.mpr ⟨_,mem,rfl⟩
  simp only [introduce] at ok
  split at ok
  · rename_i nd
    cases ok
    exact ⟨fun present => (List.nodup_append.mp nd).2.2 _ hit _ present rfl,
      by rw [nd.count]; simp [hit]⟩
  · contradiction

theorem noReinit {ops a l s st other p lock o batch life past x i t}
    (h : Admitted ops a l s st other p lock o batch)
    (slot : ((x,i),t) ∈ o.slots) (keep : x ≠ "_")
    (existsAlready : (life,s.unit,i) ∈ past) :
    introduce life batch past = none := by
  cases e : introduce life batch past with
  | none => rfl
  | some => exact ((once h slot keep e).1 existsAlready).elim

-- A visit to an initialized static group reuses the whole group. Reject
-- mixed first/repeat groups instead of partially initializing them.
def visit (life : Life) (store : Store) (past : Ledger) : Option (Bool × Ledger) :=
  if life == .persistent && (keys life store).all (past.contains ·)
  then some (false,past)
  else (introduce life store past).map (fun next => (true,next))

theorem staticReentry {store past after}
    (ok : introduce .persistent store past = some after) :
    visit .persistent store after = some (false,after) := by
  simp only [introduce] at ok
  split at ok
  · cases ok
    simp [visit,List.all_eq_true]; grind
  · contradiction


-- The guarantee persists after arbitrary permitted operations. A write
-- through a native reference can affect its target, but never unlocks
-- the binding or any previously protected storage reachable through it.
def FrozenCell (c : Cell) := ∀ p, Reach p → Restricted c.flow p

theorem exactReach {p} (h : precise p = true) : Reach p := by
  rw [← reach,List.all_eq_true]
  intro s m
  have k := List.all_eq_true.mp h s m
  cases s <;> first | rfl | contradiction

theorem preserved {l c ps incoming out} (frozenCell : FrozenCell c)
    (store : assignAt l c ps incoming = some out) :
    out.ty = c.ty ∧ ∀ p, Restricted c.flow p → Restricted out.flow p := by
  cases e : locate l c.ty ps with
  | none => simp [assignAt,e] at store
  | some pair =>
    obtain ⟨p,t⟩ := pair
    obtain ⟨legal,_,_,rfl⟩ := (storeExact (location.mp e)).mp store
    have multi := Bool.eq_false_iff.mpr (fun h => legal (frozenCell p (exactReach h)))
    exact ⟨rfl,fun _ h => uncertain multi h⟩

inductive Action where
  | use (parts : List Part) (kind : UseKind)
  | store (parts : List Part) (value : Flow)
  | merge (alternative : Flow)
  deriving DecidableEq, Repr

def advance (l : LayoutOf) (c : Cell) : Action → Option Cell
  | .use ps k => if allows l c ps k then some c else none
  | .store ps v => assignAt l c ps v
  | .merge other => some ⟨c.ty,.join c.flow other⟩

def trace (l : LayoutOf) (c : Cell) : List Action → Option Cell
  | [] => some c
  | e::es => (advance l c e).bind fun next => trace l next es

-- The demand on every action, independently of the evolving permissions.
-- Reads have no write demand. Unresolved projections cannot be admitted.
def Legal (l : LayoutOf) (ty : Ty) : Action → Prop
  | .merge _ => True
  | .store ps _ => ∃ p t, Located l ty ps p t ∧ ¬ Reach p ∧
      ∀ parent, p = parent ++ [.entry] → ¬ Reach parent
  | .use ps k => ∃ p t, Located l ty ps p t ∧ ∀ q, demand t k = some q →
      ¬ Reach (p ++ q) ∧ ∀ parent, p ++ q = parent ++ [.entry] → ¬ Reach parent

theorem progress {l c out e} (fixed : FrozenCell c) (ok : advance l c e = some out) :
    out.ty = c.ty ∧ FrozenCell out ∧ Legal l c.ty e := by
  cases e with
  | merge other =>
    cases ok
    exact ⟨rfl,fun p h => .left (fixed p h),True.intro⟩
  | store ps v =>
    obtain ⟨same,retained⟩ := preserved fixed ok
    refine ⟨same,fun p h => retained p (fixed p h),?_⟩
    cases eq : locate l c.ty ps with
    | none => simp [advance,assignAt,eq] at ok
    | some pair =>
      obtain ⟨p,t⟩ := pair
      have loc := location.mp eq
      obtain ⟨free,header,_,_⟩ := (storeExact loc).mp ok
      refine ⟨_,_,loc,fun h => free (fixed p h),?_⟩
      intro parent dest within
      rw [dest,mapHeader,(exactPath _ _).mpr (fixed _ within)] at header
      contradiction
  | use ps k =>
    simp only [advance] at ok
    split at ok
    · rename_i pass
      cases ok
      refine ⟨rfl,fixed,?_⟩
      cases eq : locate l c.ty ps with
      | none => simp [allows,eq] at pass
      | some pair =>
        obtain ⟨p,t⟩ := pair
        have loc := location.mp eq
        refine ⟨_,_,loc,?_⟩
        intro q need
        obtain ⟨free,header⟩ := allowed loc need pass
        refine ⟨fun h => free (fixed _ h),?_⟩
        intro parent dest within
        rw [dest,mapHeader,(exactPath _ _).mpr (fixed _ within)] at header
        contradiction
    · contradiction

theorem allActions {l c actions out} (fixed : FrozenCell c) (ok : trace l c actions = some out) :
    out.ty = c.ty ∧ FrozenCell out ∧ ∀ e ∈ actions, Legal l c.ty e := by
  induction actions generalizing c with
  | nil =>
    cases ok
    exact ⟨rfl,fixed,by simp⟩
  | cons e es ih =>
    obtain ⟨next,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨same,still,here⟩ := progress fixed step
    obtain ⟨ty,done,later⟩ := ih still rest
    rw [same] at later
    exact ⟨ty.trans same,done,by simpa using And.intro here later⟩

-- Compose the lexer, declaration reader, type checker, group installation
-- and access checker. No premise that the proposed action list is legal.
def checkName (l : LayoutOf) (s : Scope) (store : Store) (x : String) (actions : List Action) :=
  (lookupCell s store x).bind fun c => trace l c actions

theorem sourceTrace {raw start before ts t tail}
    (src : Source raw start (before ++ (ts ++ t::tail))) (written : Written ts) (stop : Stop t)
    (ops a l s st other) :
    ∃ g ty sep vs last, Declaration {} ts (record g ty sep vs last) sep ∧
      ∀ n flag o batch x pos u actions out, immutable sep = true →
        readLocal ops a l s st other raw before.length n flag = some (o,batch) →
        ((x,pos),u) ∈ o.slots → x ≠ "_" →
        checkName l o.after (batch ++ st) x actions = some out →
        out.ty = u ∧ FrozenCell out ∧ ∀ e ∈ actions, Legal l u e := by
  obtain ⟨g,ty,sep,vs,last,decl,_,rd⟩ := fromSource src written stop ops a l s st other
  refine ⟨g,ty,sep,vs,last,decl,?_⟩
  intro n flag o batch x pos u actions out lock read slot keep ok
  have h := (rd _ _ _ _).mp read
  rw [lock] at h
  obtain ⟨c,hit,rfl,protect⟩ := immutableSlot h slot keep
  rw [checkName,hit,Option.bind_some] at ok
  exact allActions protect ok

end ThorLocalAccess
