import ThorPackage
import ThorHeap

/- Evaluation for the bytes checked by ThorInput and ThorPackage.
   Private registers are values in the target evaluator, never source slots.
   A world keeps the observable call trace even on an abrupt exit. -/
namespace ThorEvaluation
open ThorSemantics ThorInput
open ThorTranslation (widen nativeLocation)
local notation "thenDo" => ThorSemantics.bind

def decimal (digits : Bytes) : Nat :=
  digits.foldl (fun n d => n * 10 + (d - 48)) 0

inductive Argument where
  | scalar (value : Int)
  | writer (address : Nat) (value : View)

abbrev Calls := Bytes → Argument → Action Int

-- Arguments are by value except for the explicit slice cell. A callee
-- cannot see its caller's private scalar registers. Trace names have a
-- length delimiter, so two calls cannot collapse into a single spelling.
def invoke (calls : Calls) (name : Bytes) (arg : Argument) : Action Int := fun s =>
  let entry := {s with vars := [], trace := s.trace ++ name.length :: name}
  let (out,t) := calls name arg entry
  (out,{t with vars := s.vars})

theorem invoke_sim (visible : List Nat) (calls : Calls) (name : Bytes) (a : Argument) :
    Sim (Agree visible) (invoke calls name a) (invoke calls name a) := by
  rintro ⟨vs,h,c,b,t⟩ ⟨ws,g,d,e,u⟩ ⟨rt,rh,rc,rb,env⟩
  simp only at rt rh rc rb env
  subst u g d e
  exact ⟨rfl,rfl,rfl,rfl,rfl,env⟩

def fetch (x : Nat) : Action Int := fun s =>
  match s.vars.lookup x with
  | some (.num n) => (.ok n,s)
  | _ => (.error .rejected,s)

def loadCell (v : View) (j : Nat) : Action Int := fun s =>
  match (contents s v.header)[j]? with
  | some n => (.ok n,s)
  | none => (.error .invalid,s)

-- Only a bounds error from this particular access changes classification.
-- Never convert a trap raised by the index, a call or an enclosing operand.
inductive Bounds where
  | checked | unchecked

def guardBounds (mode : Bounds) (a : Action α) : Action α :=
  match mode with
  | .checked => a
  | .unchecked => fun s =>
    match a s with
    | (.error .trap,t) => (.error .invalid,t)
    | other => other

theorem bounds_sim {a b : Action α} {R} (mode : Bounds) (h : Sim R a b) :
    Sim R (guardBounds mode a) (guardBounds mode b) := by
  cases mode with
  | checked => exact h
  | unchecked =>
    intro s t st
    obtain ⟨r,q⟩ := h s t st
    rcases ha : a s with ⟨x,u⟩
    rcases hb : b t with ⟨y,v⟩
    simp only [ha,hb,guardBounds] at r q ⊢
    subst y
    cases x with
    | ok => exact ⟨rfl,q⟩
    | error z => cases z <;> exact ⟨rfl,q⟩

-- The checked host production uses signed 64-bit int. Literals are at
-- most nine digits. A runtime negation can still hit the signed minimum.
def negate (n : Int) := ThorCore.reprInt ⟨63,true⟩ (-n)

def evaluate (m : Bounds) (f : Calls) : Term → Action Int
  | .literal ds => done (decimal ds)
  | .localRef x => fetch x
  | .neg x => thenDo (evaluate m f x) fun n => done (negate n)
  | .call name x => thenDo (evaluate m f x) fun n => invoke f name (.scalar n)
  | .replace name x y => thenDo (ThorHeap.view y) fun v => invoke f name (.writer x v)
  | .subscript x i => thenDo (ThorHeap.view x) fun v =>
    thenDo (evaluate m f i) fun n =>
    thenDo (guardBounds m (locate v n false)) (loadCell v)

-- The target evaluates a base into a private register before evaluating
-- its bound. Direct Odin subscripts have no normalization operation.
inductive Code where
  | number (n : Nat)
  | slot (x : Nat)
  | minus (a : Code)
  | apply (name : Bytes) (arg : Code)
  | change (name : Bytes) (cell src : Nat)
  | access (x : Nat) (bound : Code)

def lower : Term → Code
  | .literal ds => .number (decimal ds)
  | .localRef x => .slot x
  | .neg x => .minus (lower x)
  | .call name x => .apply name (lower x)
  | .replace name x y => .change name x y
  | .subscript x i => .access x (lower i)

def normalized (idx : Code) (size : Nat) (value : Int) : Int :=
  match idx with
  | .number _ => value
  | _ => widen size value

def address (m : Bounds) (write : Bool) (slot : Nat) (idx : Code)
    (run : Action Int) (k : View → Nat → Action α) : Action α :=
  thenDo (ThorTranslation.capture (ThorHeap.view slot) (fun _ => run)) fun (v,n) =>
    thenDo (guardBounds m (nativeLocation v (normalized idx v.size n) write)) (k v)

def execute (m : Bounds) (f : Calls) : Code → Action Int
  | .number n => done n
  | .slot x => fetch x
  | .minus x => thenDo (execute m f x) fun n => done (negate n)
  | .apply name x => thenDo (execute m f x) fun n => invoke f name (.scalar n)
  | .change name x y => thenDo (ThorHeap.view y) fun v => invoke f name (.writer x v)
  | .access x i => address m false x i (execute m f i) loadCell

theorem address_order (m : Bounds) (f : Calls) (w : Bool) (slot : Nat)
    (i : Term) (k : View → Nat → Action α) :
    address m w slot (lower i) (evaluate m f i) k =
      thenDo (ThorHeap.view slot) fun v => thenDo (evaluate m f i) fun n =>
        thenDo (guardBounds m (locate v n w)) (k v) := by
  unfold address
  rw [ThorTranslation.registers]
  congr 1
  funext v
  cases i with
  | literal ds =>
    change thenDo (guardBounds m (nativeLocation v (decimal ds) w)) (k v) = thenDo (guardBounds m (locate v (decimal ds) w)) (k v)
    rw [← ThorTranslation.location, (ThorTranslation.unsigned _ _).1]
  | _ => simp only [lower,normalized,ThorTranslation.location]

theorem expression (m : Bounds) (f : Calls) (t : Term) :
    execute m f (lower t) = evaluate m f t := by
  induction t with
  | literal | localRef | replace => rfl
  | neg _ ih | call _ _ ih => simp only [lower,execute,evaluate,ih]
  | subscript x i ih =>
    rw [lower,execute,ih,address_order]
    rfl

def usesSlot : Term → List Nat
  | .localRef x => [x]
  | .neg i | .subscript _ i | .call _ i => usesSlot i
  | .replace .. | .literal .. => []

theorem child (m : Bounds) (f : Calls) (shown : List Nat) (t : Term)
    (ok : usesSlot t ⊆ shown) :
    Sim (Agree shown) (evaluate m f t) (execute m f (lower t)) := by
  rw [expression]
  induction t with
  | literal => exact ThorTranslation.pure_action _ _
  | localRef x =>
    intro s u h
    have eq := h.2.2.2.2 x (ok (by simp [usesSlot]))
    simp only [evaluate,fetch,eq]
    split <;> exact ⟨rfl,h⟩
  | neg _ ih =>
    rw [evaluate]
    exact sim_bind (ih ok) fun _ => ThorTranslation.pure_action _ _
  | call _ _ ih =>
    rw [evaluate]
    exact sim_bind (ih ok) fun _ => invoke_sim _ _ _ _
  | replace =>
    rw [evaluate]
    exact sim_bind (ThorHeap.view_sim _ _) fun _ => invoke_sim _ _ _ _
  | subscript x i ih =>
    rw [evaluate]
    apply sim_bind (ThorHeap.view_sim _ _)
    intro v
    apply sim_bind (ih ok)
    intro n
    apply sim_bind (bounds_sim m (ThorTranslation.bound_action _ _ _ _))
    intro j s u h
    simp only [loadCell,contents,h.2.2.1]
    split <;> exact ⟨rfl,h⟩

def inputs (run : Term → Action Int) (ts : Nat → Term) (slots : Nat → Nat) :
    ThorTranslation.Inputs := ⟨fun i => run (ts i),fun i => ThorHeap.view (slots i)⟩

theorem operands (m : Bounds) (f : Calls) (shown : List Nat)
    (ts : Nat → Term) (slots : Nat → Nat) (ok : ∀ i, usesSlot (ts i) ⊆ shown) :
    ThorTranslation.Operands shown (inputs (evaluate m f) ts slots)
      (inputs (execute m f ∘ lower) ts slots) :=
  ⟨fun i => child m f shown _ (ok i),fun _ => ThorHeap.view_sim _ _⟩

theorem derived (f : Calls) (shown : List Nat) (ts : Nat → Term) (slots : Nat → Nat)
    (ok : ∀ i, usesSlot (ts i) ⊆ shown) (s : ThorTranslation.Source)
    (t : ThorTranslation.Target) (pass : ThorTranslation.accepts s t) :
    Sim (Agree shown) (ThorTranslation.source (inputs (evaluate .checked f) ts slots) s)
      (ThorTranslation.target (inputs (execute .checked f ∘ lower) ts slots) t) :=
  ThorTranslation.validated_sim (operands .checked f shown ts slots ok) s t pass

-- A place has no expression or header slot left to re-evaluate. The
-- absolute cell includes a subview's start, and belongs to a generation.
inductive Place where
  | localVar (id : Nat)
  | cell (root position : Nat)
  deriving DecidableEq

def pin (v : View) (j : Nat) : Action Place := done (.cell v.header.root j)

def destination (m : Bounds) (f : Calls) : Term → Action Place
  | .localRef x => done (.localVar x)
  | .subscript x i => thenDo (ThorHeap.view x) fun v =>
    thenDo (evaluate m f i) fun n =>
    thenDo (guardBounds m (locate v n true)) (pin v)
  | _ => stop .rejected

def pointer (m : Bounds) (f : Calls) : Code → Action Place
  | .slot x => done (.localVar x)
  | .access x i => address m true x i (execute m f i) pin
  | _ => stop .rejected

theorem pinning (m : Bounds) (f : Calls) (x : Term) :
    pointer m f (lower x) = destination m f x := by
  cases x with
  | subscript => simp only [lower,pointer,expression,address_order,destination]
  | _ => rfl

-- Only the original view supplies the root, base and length. The state
-- after evaluating the index need not bind the base slot to this view.
theorem saved_cell (m : Bounds) (f : Calls) (x : Nat) (i : Term)
    (v : View) (n : Int) (s t u : World)
    (base : ThorHeap.view x s = (.ok v,t)) (index : evaluate m f i t = (.ok n,u))
    (live : u.heap.alive v.header.root = true) (permitted : v.writable = true)
    (bounds : 0 ≤ offset v.size n ∧ offset v.size n < (v.size : Int))
    (fits : v.base + (offset v.size n).toNat < (contents u v.header).length) :
    pointer m f (lower (.subscript x i)) s =
      (.ok (.cell v.header.root (v.base + (offset v.size n).toNat)),u) := by
  rw [pinning]
  cases m <;> simp [destination,ThorSemantics.bind,base,index,locate,guardBounds,live,
    permitted,bounds,fits,pin,done]

theorem permission (v : View) (i : Int) (s : World)
    (live : s.heap.alive v.header.root = true) (ro : v.writable = false) (m : Bounds) :
    guardBounds m (locate v i true) s = (.error .rejected,s) := by
  cases m <;> simp [guardBounds,locate,live,ro]

def commit (p : Place) (n : Int) : Cmd :=
  match p with
  | .localVar x => assign x .integer (.num n)
  | .cell r j => fun s =>
    let xs := (s.cells.lookup r).getD []
    if s.heap.alive r ∧ j < xs.length then
      (.ok (),{s with cells := (r,xs.set j n)::s.cells})
    else (.error .invalid,s)

theorem retired (s : World) (r j : Nat) (n : Int) (gone : s.heap.alive r = false) :
    commit (.cell r j) n s = (.error .invalid,s) := by simp [commit,gone]

-- Independent of all current slot bindings. Only the saved address matters.
theorem committed (s t : World) (r j : Nat) (n : Int)
    (w : commit (.cell r j) n s = (.ok (),t)) :
    ((t.cells.lookup r).getD [])[j]? = some n ∧
    (∀ k, k ≠ r → t.cells.lookup k = s.cells.lookup k) ∧
    t.heap = s.heap ∧ t.vars = s.vars ∧ t.spans = s.spans ∧ t.trace = s.trace := by
  simp only [commit] at w
  split at w
  · rename_i good
    cases w
    simp [List.lookup,List.getElem?_set_self good.2]
    intro k h
    rw [show (k == r) = false by exact beq_eq_false_iff_ne.mpr h]
  · cases w

theorem other_cell (s t : World) (r j k : Nat) (n : Int) (other : k ≠ j)
    (w : commit (.cell r j) n s = (.ok (),t)) :
    ((t.cells.lookup r).getD [])[k]? = ((s.cells.lookup r).getD [])[k]? := by
  simp only [commit] at w
  split at w
  · cases w
    simp [List.lookup,List.getElem?_set_ne (Ne.symm other)]
  · cases w

-- Source phases. Any nonlocal outcome in one phase cancels the rest.
def collect (act : Term → Action α) : List Term → Action (List α)
  | [] => done []
  | t::ts => thenDo (act t) fun v => thenDo (collect act ts) fun vs => done (v::vs)

def stores : List Place → List Int → Cmd
  | [], [] => done ()
  | p::ps, x::xs => ThorSemantics.seq (commit p x) (stores ps xs)
  | _, _ => stop .rejected

def parallel (m : Bounds) (f : Calls) (left right : List Term) : Cmd :=
  thenDo (collect (destination m f) left) fun ps =>
  thenDo (collect (evaluate m f) right) (stores ps)

-- Odin evaluation uses continuations for the saved values. No source
-- expression appears in the write program, even for an aliased address.
def registers (act : Code → Action α) : List Code → (List α → Cmd) → Cmd
  | [], k => k []
  | x::xs, k => thenDo (act x) fun v => registers act xs fun vs => k (v::vs)

def writeList : List Place → List Int → Cmd
  | p::ps, x::xs => thenDo (commit p x) fun _ => writeList ps xs
  | [], [] => done ()
  | _, _ => stop .rejected

def emit (m : Bounds) (f : Calls) (left right : List Code) : Cmd :=
  registers (pointer m f) left fun ps => registers (execute m f) right (writeList ps)

theorem collected (a : Term → Action α) (b : Code → Action α)
    (h : ∀ t, b (lower t) = a t) (xs : List Term) (k : List α → Cmd) :
    registers b (xs.map lower) k = thenDo (collect a xs) k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,registers,h,collect,funext (associate _ _ _)]
    congr 1
    funext v
    rw [ih,funext (associate _ _ _)]
    rfl

-- Split at any occurrence, even if the same syntax occurs in both halves.
-- A failing occurrence observes the state after exactly its predecessors.
theorem schedule (act : Code → Action α) (xs ys : List Code) (k : List α → Cmd) :
    registers act (xs ++ ys) k =
      registers act xs (fun before => registers act ys fun after => k (before ++ after)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,registers]
    congr 1
    funext v
    exact ih (fun vs => k (v::vs))

theorem stopped_at (a : Term → Action α) (b : Code → Action α)
    (h : ∀ x, b (lower x) = a x) (xs ys : List Term) (x : Term)
    (s t u : World) (saved : List α) (why : Stop) (k : List α → Cmd)
    (past : collect a xs s = (.ok saved,t)) (fail : a x t = (.error why,u)) :
    registers b ((xs ++ x::ys).map lower) k s = (.error why,u) := by
  rw [List.map_append,schedule,collected a b h,List.map_cons]
  simp [registers,h,ThorSemantics.bind,past,fail]

theorem written (ps : List Place) (xs : List Int) : writeList ps xs = stores ps xs := by
  induction ps generalizing xs with
  | nil => cases xs <;> rfl
  | cons p ps ih =>
    cases xs with
    | nil => rfl
    | cons x xs => rw [writeList,ih,stores]; rfl

theorem assignment (m : Bounds) (f : Calls) (left right : List Term) :
    emit m f (left.map lower) (right.map lower) = parallel m f left right := by
  unfold emit parallel
  rw [collected _ _ (pinning m f)]
  congr 1
  funext ps
  rw [collected _ _ (expression m f), funext (written ps)]

theorem no_write (m : Bounds) (f : Calls) (left right : List Term)
    (s t u : World) (ps : List Place) (why : Stop)
    (places : collect (destination m f) left s = (.ok ps,t))
    (exit : collect (evaluate m f) right t = (.error why,u)) :
    emit m f (left.map lower) (right.map lower) s = (.error why,u) := by
  rw [assignment]
  simp [parallel,ThorSemantics.bind,places,exit]

theorem no_values (m : Bounds) (f : Calls) (left right : List Term)
    (s t : World) (why : Stop)
    (exit : collect (destination m f) left s = (.error why,t)) :
    emit m f (left.map lower) (right.map lower) s = (.error why,t) := by
  rw [assignment]
  exact abort _ _ _ _ _ exit

theorem overlap (s t : World) (r j : Nat) (a b : Int)
    (ok : writeList [.cell r j,.cell r j] [a,b] s = (.ok (),t)) :
    ((t.cells.lookup r).getD [])[j]? = some b := by
  simp only [writeList,ThorSemantics.bind,done] at ok
  split at ok
  · split at ok
    · rename_i w
      cases ok
      exact (committed _ _ _ _ _ w).1
    · cases ok
  · cases ok

-- Specialize the general lowering theorem to the hard ordering case.
-- The post-call read can now refer to a different header. The first
-- write is still to r,j and the second receives the post-call value.
theorem rebind (m : Bounds) (f : Calls) (x y z r j : Nat) (i : Term) (g : Bytes)
    (s t u v q : World) (a b : Int)
    (saved : destination m f (.subscript x i) s = (.ok (.cell r j),t))
    (changed : evaluate m f (.replace g x y) t = (.ok a,u))
    (read : evaluate m f (.subscript x i) u = (.ok b,v))
    (write : commit (.cell r j) a v = (.ok (),q)) :
    let left := [Term.subscript x i,.localRef z]
    let right := [Term.replace g x y,.subscript x i]
    emit m f (left.map lower) (right.map lower) s =
      (.ok (),{q with vars := (z,.num b)::q.vars}) ∧
    ((q.cells.lookup r).getD [])[j]? = some a := by
  dsimp only
  rw [assignment]
  refine ⟨?_,(committed _ _ _ _ _ write).1⟩
  simp only [parallel,collect,stores,ThorSemantics.seq,ThorSemantics.bind,
    saved,changed,read,write,show destination m f (.localRef z) = done (.localVar z) from rfl,done]
  rfl

-- The source evaluates predicates as values. The target jumps directly
-- to one of two continuations, without running the skipped calls.
def test (m : Bounds) (f : Calls) : Test → Action Bool
  | .equal a b => thenDo (evaluate m f a) fun x =>
    thenDo (evaluate m f b) fun y => done (decide (x = y))
  | .both a b => choose (test m f a) (test m f b) (done false)
  | .either a b => choose (test m f a) (done true) (test m f b)

def jump (m : Bounds) (f : Calls) : Test → Cmd → Cmd → Cmd
  | .equal a b, yes, no => thenDo (execute m f (lower a)) fun x =>
    thenDo (execute m f (lower b)) fun y => if x = y then yes else no
  | .both a b, yes, no => jump m f a (jump m f b yes no) no
  | .either a b, yes, no => jump m f a yes (jump m f b yes no)

theorem branches (m : Bounds) (f : Calls) (g : Test) (yes no : Cmd) :
    jump m f g yes no = choose (test m f g) yes no := by
  induction g generalizing yes no with
  | equal a b =>
    simp only [jump,test,expression,choose,funext (associate _ _ _)]
    congr 1
    funext x
    congr 1
    funext y
    by_cases h : x = y <;> simp [h] <;> rfl
  | both a b ia ib | either a b ia ib =>
    rw [jump,ia,ib,test]
    unfold choose
    rw [funext (associate _ _ _)]
    congr 1
    funext c
    cases c <;> rfl

def endPoint (run : Term → Action Int) (d : Int) : Option Term → Action Int
  | none => done d
  | some i => run i

def sliceView (m : Bounds) (f : Calls) (x : Nat) (a b : Option Term) : Action View :=
  thenDo (ThorHeap.view x) fun v =>
    thenDo (endPoint (evaluate m f) 0 a) fun l =>
    thenDo (endPoint (evaluate m f) v.size b) fun r =>
      guardBounds m (project v l r)

def targetSection (m : Bounds) (f : Calls) (x : Nat) (a b : Option Term) : Action View :=
  let arg := endPoint (execute m f ∘ lower)
  let pair := ThorTranslation.capture (ThorHeap.view x) fun v =>
    ThorTranslation.capture (arg 0 a) fun _ => arg v.size b
  thenDo pair fun (v,l,r) =>
    guardBounds m (ThorTranslation.nativeSlice v (widen v.size l) (widen v.size r))

theorem sections (m : Bounds) (f : Calls) (x : Nat) (a b : Option Term) :
    targetSection m f x a b = sliceView m f x a b := by
  have runs : execute m f ∘ lower = evaluate m f := funext (expression m f)
  simp only [targetSection,sliceView,runs,ThorTranslation.registers,ThorTranslation.slicing]

def finish (arg : Action Int) : Cmd :=
  thenDo arg fun n => stop (.returned [.num n])

-- Local constants denote read-only storage. Roots are fresh logical
-- names on entry. Physical sharing of equal immutable contents is not
-- observable in this fragment (no address comparison or mutable escape).
def constantData (x : Nat) (data : List Bytes) : Cmd :=
  let items := data.map fun bytes => Int.ofNat (decimal bytes)
  thenDo (allocate x items) fun _ =>
    thenDo (ThorHeap.view x) fun v => ThorHeap.saveView x {v with writable := false}

def statement (m : Bounds) (f : Calls) : Operation → Cmd
  | .param .. | .enter | .leave => done ()
  | .constantSlice _ x data => constantData x data
  | .copySlice _ x y | .storeHeader x y => ThorHeap.loan y x
  | .sectionOf _ x y a b => thenDo (sliceView m f y a b) (ThorHeap.saveView x)
  | .init _ x e => thenDo (evaluate m f e) fun n => assign x .integer (.num n)
  | .assign left right => parallel m f left right
  | .result e => finish (evaluate m f e)
  | .early g val => choose (test m f g) (finish (evaluate m f val)) (done ())

def instruction (m : Bounds) (f : Calls) : Operation → Cmd
  | .param .. | .enter | .leave => done ()
  | .constantSlice _ x data => constantData x data
  | .copySlice _ x y | .storeHeader x y => thenDo (ThorHeap.view y) (ThorHeap.saveView x)
  | .sectionOf _ x y a b => thenDo (targetSection m f y a b) (ThorHeap.saveView x)
  | .init _ x e => thenDo (execute m f (lower e)) (commit (.localVar x))
  | .assign left right => emit m f (left.map lower) (right.map lower)
  | .result e => finish (execute m f (lower e))
  | .early g val => jump m f g (finish (execute m f (lower val))) (done ())

theorem operation (m : Bounds) (f : Calls) (o : Operation) :
    instruction m f o = statement m f o := by
  cases o <;> simp only [instruction,statement,branches,expression,sections,assignment] <;> rfl

abbrev Machine := Bounds → Calls → Operation → Cmd

def run (engine : Machine) (m : Bounds) (f : Calls) (ops : List Operation) : Cmd :=
  ops.foldr (fun op next => ThorSemantics.seq (engine m f op) next) (done ())

theorem sequence (m : Bounds) (f : Calls) (ops : List Operation) :
    run instruction m f ops = run statement m f ops := by
  unfold run
  simp only [operation]

theorem early_return (m : Bounds) (f : Calls) (g : Test) (value : Term)
    (tail : List Operation) (s t u : World) (n : Int)
    (taken : test m f g s = (.ok true,t)) (val : evaluate m f value t = (.ok n,u)) :
    run instruction m f (.early g value::tail) s = (.error (.returned [.num n]),u) := by
  rw [sequence]
  simp [run,statement,choose,finish,ThorSemantics.seq,ThorSemantics.bind,taken,val,stop]

-- A call frame has its own slot numbers. The writer's slot zero is
-- reserved for the addressed caller slot. It can only be assigned, never
-- read through the cell. Leave it absent until the first header store.
abbrev Bodies := List (Bytes × Bool × List Operation)
structure Module where
  path : Bytes
  code : Bodies
  names : List (Bytes × Bytes × Bytes)
  constants : List (List Bytes)

def single (code : Bodies) : Module :=
  ⟨[],code,code.map (fun row => (row.1,[],row.1)),[]⟩

def unitOf (p : ThorPackage.Plan) : Module :=
  ⟨p.unit.file.src,operations p.procedures,
   p.links.map (fun b => (b.spelling,b.owner,b.decl.name)),
   p.globals.map (fun row => row.2.values.map Token.text)⟩

def installData (start : Nat) (data : List (List Bytes)) : Cmd :=
  data.zipIdx.foldr (fun row rest => ThorSemantics.seq (constantData (start + row.2) row.1) rest)
    (done ())

def enterFrame (arg : Argument) (data : List (List Bytes)) : Cmd :=
  match arg with
  | .scalar n => ThorSemantics.seq (assign 0 .integer (.num n)) (installData 1 data)
  | .writer _ v => ThorSemantics.seq (ThorHeap.saveView 1 v) (installData 2 data)

def leaveFrame (arg : Argument) (s u : World) : World :=
  let t := {s with trace := u.trace,
                   cells := u.cells.filter (fun row => row.1 < s.heap.live.length)}
  match arg,u.heap.get 0,u.spans.lookup 0 with
  | .writer addr _,some h,some span =>
    {t with heap := t.heap.put addr h, spans := (addr,span)::t.spans}
  | _,_,_ => t

def invokeBody (arg : Argument) (data : List (List Bytes)) (body : Cmd) : Action Int := fun s =>
  let frame := {s with vars := [], heap := {s.heap with slots := []}, spans := []}
  let (out,u) := ThorSemantics.seq (enterFrame arg data) body frame
  let t := leaveFrame arg s u
  match out with
  | .error (.returned [.num n]) => (.ok n,t)
  | .error why => (.error why,t)
  | .ok _ => (.error .rejected,t)

-- The same file-local spelling can resolve differently in a nested call.
-- A depth cutoff is an explicit incomplete observation, never success.
def dispatch (engine : Machine) (m : Bounds) (modules : List Module) :
    Nat → Module → Calls
  | 0, _, _, _ => stop .limit
  | depth+1, caller, name, arg =>
    match caller.names.lookup name with
    | none => stop .rejected
    | some (file,decl) =>
      match modules.find? (fun u => u.path == file) with
      | none => stop .rejected
      | some unit =>
        match unit.code.lookup decl with
        | some (true,ops) =>
          invokeBody arg unit.constants
            (run engine m (dispatch engine m modules depth unit) ops)
        | _ => stop .rejected

theorem calls (m : Bounds) (modules : List Module) (depth : Nat) (caller : Module) :
    dispatch instruction m modules depth caller = dispatch statement m modules depth caller := by
  induction depth generalizing caller with
  | zero => rfl
  | succ depth ih =>
    funext name arg
    simp only [dispatch,ih,sequence]

def bodyOf (engine : Machine) (m : Bounds) (modules : List Module)
    (depth : Nat) (u : Module) (name : Bytes) : Cmd :=
  match u.code.lookup name with
  | none => stop .rejected
  | some (_,ops) =>
    let arity := (ops.takeWhile fun op => match op with | .param .. => true | _ => false).length
    ThorSemantics.seq (installData arity u.constants)
      (run engine m (dispatch engine m modules depth u) ops)

def Preserved (modules : List Module) (u : Module) : Prop :=
  ∀ m depth name, bodyOf instruction m modules depth u name =
    bodyOf statement m modules depth u name

theorem body_preserved (modules : List Module) (u : Module) : Preserved modules u := by
  intro m depth name
  simp only [bodyOf,calls,sequence]

theorem locals {env sigs t} (h : Integer env sigs t) :
    usesSlot t ⊆ env.map Local.id := by
  induction h with
  | literal | replace => simp [usesSlot]
  | scalar ok =>
    simp [visible,List.any_eq_true] at ok
    obtain ⟨x,hx,eq,_⟩ := ok
    simp [usesSlot,List.mem_map]
    exact ⟨x,hx,eq.1⟩
  | neg _ ih | subscript _ _ ih | call _ _ _ ih => exact ih

-- Derive both the expression simulation and the hypothesis of the
-- existing local translation theorem from the event's actual bindings.
def CheckedChildren (ps : List Procedure) : Prop :=
  ∀ p ∈ ps, ∀ e ∈ p.events,
    (∀ t ∈ ThorInput.operands e.op, Integer e.locals e.calls t) ∧
    ∀ (ts : Nat → Term) (slots : Nat → Nat), (∀ i, ts i ∈ ThorInput.operands e.op) →
    ∀ f : Calls,
      (∀ m, ThorTranslation.Operands (e.locals.map Local.id)
        (inputs (evaluate m f) ts slots) (inputs (execute m f ∘ lower) ts slots)) ∧
      ∀ s t, ThorTranslation.accepts s t →
        Sim (Agree (e.locals.map Local.id))
          (ThorTranslation.source (inputs (evaluate .checked f) ts slots) s)
          (ThorTranslation.target (inputs (execute .checked f ∘ lower) ts slots) t)

theorem children {ps : List Procedure} (ok : checkedFile ps = true) :
    CheckedChildren ps := by
  intro p hp e he
  have hevent := List.all_eq_true.mp (List.all_eq_true.mp ok p hp) e he
  have typed : ∀ t ∈ ThorInput.operands e.op, Integer e.locals e.calls t :=
    fun t ht => integer_sound (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hevent).1 t ht)
  refine ⟨typed,?_⟩
  intro ts slots allowed f
  have scope := fun i => locals (typed (ts i) (allowed i))
  exact ⟨fun m => operands m f _ ts slots scope,derived f _ ts slots scope⟩

theorem file_children {native raw ps} (read : derive native raw = some ps) :
    CheckedChildren ps := by
  apply children
  simp only [checkedFile,List.all_eq_true]
  exact fun _ hp _ he => event_checked read hp he

theorem direct {src dst} (ok : ThorInput.accepts src dst = true) :
    ∃ a b, derive false src = some a ∧ derive true dst = some b ∧ CheckedChildren a ∧
      ∀ m depth name, let x := single (operations a); let y := single (operations b)
                    bodyOf instruction m [y] depth y name =
                    bodyOf statement m [x] depth x name := by
  obtain ⟨a,b,ha,hb,eq⟩ := paired ok
  refine ⟨a,b,ha,hb,file_children ha,?_⟩
  rw [eq]
  exact body_preserved _ _

theorem generated {src dst path salt} (ok : ThorInput.generated src dst path salt = true) :
    ∃ ps, derive false src = some ps ∧ image src path salt ps = some dst ∧
      CheckedChildren ps ∧ let u := single (operations ps); Preserved [u] u := by
  obtain ⟨ps,hp,render⟩ := reconstructed ok
  exact ⟨ps,hp,render,file_children hp,body_preserved _ _⟩

theorem package {c fs out hints observed}
    (ok : ThorPackage.check c fs out hints observed = true) :
    ∃ b, ThorPackage.read c fs = some b ∧ ThorPackage.linked b = true ∧
      ThorPackage.resources c b = observed ∧ ThorPackage.covers c b fs out hints = true ∧
      ∀ p ∈ b.plans, CheckedChildren p.procedures ∧
        Preserved (b.plans.map unitOf) (unitOf p) := by
  obtain ⟨b,read,_,links,plans,resources,covers⟩ := ThorPackage.package_checked ok
  refine ⟨b,read,links,resources,covers,?_⟩
  intro p hp
  have valid := plans p hp
  simp only [ThorPackage.soundPlan,Bool.and_eq_true] at valid
  exact ⟨children valid.1.1.1.2,body_preserved _ _⟩

end ThorEvaluation
