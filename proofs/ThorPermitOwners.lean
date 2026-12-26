import ThorPermitContract

/- A ticket is the authority to dispose of one complete allocation. A
   view carries an address but no ticket, even when it spans every cell.
   Issued slots are never forgotten. A move refreshes the epoch. -/
namespace ThorPermitOwners
open ThorRegions (Ref)
open ThorPermitAccess (Reason)
open ThorTyped (Site)
open ThorContracts (Scratch reclaim scratch)
open ThorStorage (Tree flatten promote roots count)
set_option maxHeartbeats 2400000

structure Block where
  owner : Ref
  data : List Int
  named : Option Site
  deriving DecidableEq

structure State where
  issued : List Nat := []
  live : List Block := []
  deriving DecidableEq

def State.ids (s : State) := s.live.map (fun b => b.owner.slot)

def Good (s : State) : Prop :=
  s.ids.Nodup ∧ ∀ b ∈ s.live, b.owner.slot ∈ s.issued ∧ b.owner.base = 0 ∧
    b.owner.size = b.data.length ∧ b.owner.writable = true

inductive Handle where
  | ticket (v : Ref)
  | borrow (v : Ref)
  deriving DecidableEq

inductive Action where
  | acquire (slot : Nat) (kind : ThorRegions.Kind) (data : List Int) (named : Option Site)
  | use (v : Ref) (write : Bool)
  | drop (v : Handle)
  | move (v : Handle) (name : Option Site)
  | resize (v : Handle) (data : List Int)
  deriving DecidableEq

def current (s : State) : Handle → Option Block
  | .ticket v => s.live.find? fun b => decide (b.owner = v)
  | .borrow _ => none
def remove (s : State) (v : Ref) : State :=
  {s with live := s.live.filter fun b => b.owner.slot != v.slot}

def push (s : State) (b : Block) : State := {s with live := b :: s.live}
def renew (s : State) (b : Block) (data : List Int) (name : Option Site) :=
  push (remove s b.owner) ⟨{b.owner with epoch := b.owner.epoch+1,size := data.length},data,name⟩

def usable (s : State) (v : Ref) (w : Bool) :=
  (!w || v.writable) && s.live.any (fun b => ThorContracts.contained b.owner v)

def step (s : State) : Action → Option State
  | .acquire i k xs n =>
    if i ∈ s.issued then none else
      some ⟨i::s.issued,⟨⟨i,0,k,0,xs.length,true⟩,xs,n⟩::s.live⟩
  | .use v w => if usable s v w then some s else none
  | .drop v => (current s v).map fun b => remove s b.owner
  | .move v n => (current s v).map fun b => renew s b b.data (n <|> b.named)
  | .resize v d => (current s v).map fun b => renew s b d b.named

theorem exactOwner {s v b} (hit : current s v = some b) :
    b ∈ s.live ∧ v = .ticket b.owner := by
  cases v with
  | borrow => contradiction
  | ticket r =>
    unfold current at hit
    have eq : b.owner = r := by simpa using List.find?_some hit
    exact ⟨List.mem_of_find?_eq_some hit,by rw [eq]⟩

theorem removed (s v) : v.slot ∉ (remove s v).ids := by
  simp [remove,State.ids]

theorem smaller {s} (inv : Good s) (v) : Good (remove s v) := by
  refine ⟨?_,fun x mem => inv.2 x (List.mem_filter.mp mem).1⟩
  exact ((List.filter_sublist).map _).nodup inv.1

theorem refreshed {s b} (inv : Good s) (mem : b ∈ s.live) (data name) :
    Good (renew s b data name) := by
  obtain ⟨i,base,_,w⟩ := inv.2 b mem
  refine ⟨List.nodup_cons.mpr ⟨removed s _,(smaller inv _).1⟩,?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hold
  · exact ⟨i,base,rfl,w⟩
  · exact (smaller inv _).2 _ hold

theorem preservation {s a t} (inv : Good s) (ok : step s a = some t) : Good t := by
  cases a with
  | acquire i k xs n =>
    simp only [step] at ok
    split at ok <;> try contradiction
    cases ok
    rename_i fresh
    refine ⟨List.nodup_cons.mpr ⟨?_,inv.1⟩,?_⟩
    · intro mem
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
      change x.owner.slot = i at eq
      exact fresh (eq ▸ (inv.2 x hx).1)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hold
      · exact ⟨by simp,rfl,rfl,rfl⟩
      · exact ⟨List.mem_cons_of_mem _ (inv.2 x hold).1,(inv.2 x hold).2⟩
  | use v w => simp [step] at ok; rw [← ok.2]; exact inv
  | drop v => simp only [step,Option.map_eq_some_iff] at ok; obtain ⟨_,_,rfl⟩ := ok; exact smaller inv _
  | move v n | resize v n =>
    simp only [step,Option.map_eq_some_iff] at ok
    obtain ⟨_,hit,rfl⟩ := ok
    exact refreshed inv (exactOwner hit).1 _ _

theorem expired (s v alias w) (same : alias.slot = v.slot) :
    usable (remove s v) alias w = false := by
  simp [usable,remove,ThorContracts.contained,same]
  grind

theorem relocation (s b data name alias w) (same : alias.slot = b.owner.slot)
    (epoch : alias.epoch = b.owner.epoch) :
    usable (renew s b data name) alias w = false := by
  simp [usable,renew,push,remove,ThorContracts.contained,same,epoch]
  grind

inductive Returned where
  | scalar
  | node (h : Handle) (children rest : Returned)
  deriving DecidableEq

def collect (s : State) : Returned → Option (List Ref × Tree)
  | .scalar => some ([],.nil)
  | .node h children rest => do
    let b ← current s h
    let (inside,a) ← collect s children
    let (more,c) ← collect s rest
    return (b.owner :: (inside ++ more),.node b.data a c)

inductive Realizes (s : State) : Returned → List Ref → Tree → Prop where
  | scalar : Realizes s .scalar [] .nil
  | node : b ∈ s.live → Realizes s children xs a → Realizes s rest ys c →
      Realizes s (.node (.ticket b.owner) children rest)
        (b.owner :: (xs ++ ys)) (.node b.data a c)

theorem complete {s b} (inv : Good s) (mem : b ∈ s.live) :
    current s (.ticket b.owner) = some b := by
  simp only [current]
  cases find : s.live.find? (fun x => decide (x.owner = b.owner)) with
  | none => have := List.find?_eq_none.mp find b mem; simp at this
  | some x =>
    have eq : x.owner = b.owner := by simpa using List.find?_some find
    exact congrArg some (ThorPermitContract.unique inv.1 (List.mem_of_find?_eq_some find)
      mem (congrArg Ref.slot eq))

theorem reads {s r vs t} (inv : Good s) :
    collect s r = some (vs,t) ↔ Realizes s r vs t := by
  constructor
  · induction r generalizing vs t with
    | scalar => intro eq; cases (show some ([],Tree.nil) = some (vs,t) from eq); exact .scalar
    | node h a c ia ic =>
      intro ok
      simp only [collect,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨b,hb,⟨xs,u⟩,left,⟨ys,v⟩,right,eq⟩ := ok
      obtain ⟨mem,rfl⟩ := exactOwner hb
      cases eq
      exact .node mem (ia left) (ic right)
  · intro ok
    induction ok with
    | scalar => rfl
    | node mem _ _ ia ic => simp [collect,complete inv mem,ia,ic]

theorem payload {s r vs t} (ok : Realizes s r vs t) :
    vs.length = count t ∧ ∀ v ∈ vs, ∃ b ∈ s.live, b.owner = v := by
  induction ok with
  | scalar => simp [count]
  | node mem _ _ ia ic =>
    refine ⟨by simp [count,ia.1,ic.1]; omega,?_⟩
    intro v hv
    simp only [List.mem_cons,List.mem_append] at hv
    rcases hv with rfl | l | r
    · exact ⟨_,mem,rfl⟩
    · exact ia.2 _ l
    · exact ic.2 _ r

def due (s : State) (vs : List Ref) :=
  s.live.find? fun b => b.named.isSome && !(vs.map Ref.slot).contains b.owner.slot

def paid (s : State) (vs : List Ref) : Bool :=
  decide (vs.map Ref.slot).Nodup && (due s vs).isNone

def receipt (s : State) (vs : List Ref) (t : Tree) : Scratch :=
  ⟨s.ids,(s.live.filter (fun b => b.named.isSome)).map (fun b => b.owner.slot),
    vs.map (fun v => (v.slot,true)),t⟩

theorem accepted {s vs t r} (inv : Good s) (ok : Realizes s r vs t) (done : paid s vs) :
    (receipt s vs t).checkExit := by
  have cert := payload ok
  simp only [paid,due,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,
    List.find?_eq_none] at done
  have ids : (receipt s vs t).ids = vs.map Ref.slot := by simp [receipt,Scratch.ids,Function.comp_def]
  unfold Scratch.checkExit
  simp only [ids,Bool.and_eq_true,List.all_eq_true]
  refine ⟨⟨⟨⟨decide_eq_true inv.1,decide_eq_true done.1⟩,decide_eq_true
    (by rw [List.length_map,cert.1]; rfl)⟩,?_⟩,?_⟩
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,mem,rfl⟩ := cert.2 v hv
    exact ⟨rfl,decide_eq_true (List.mem_map.mpr ⟨_,mem,rfl⟩)⟩
  · intro x _
    apply decide_eq_true
    by_cases named : x ∈ (receipt s vs t).named
    · obtain ⟨b,mem,rfl⟩ := List.mem_map.mp named
      have live := List.mem_filter.mp mem
      have yes := done.2 b live.1
      exact Or.inr (by simpa [live.2] using yes)
    · exact Or.inl named

def detached : ThorStorage.Layout → Prop
  | .nil => True
  | .block _ d _ a b => d ∧ detached a ∧ detached b

theorem forwarding (t first) : detached (promote (fun _ => true) t first) := by
  induction t generalizing first with
  | nil => trivial
  | node _ _ _ a b => exact ⟨rfl,a _,b _⟩

theorem promotion {s r vs t} (inv : Good s) (ok : collect s r = some (vs,t))
    (done : paid s vs) (first) :
    let out := promote (fun _ => true) t first
    let bill := receipt s vs t
    Realizes s r vs t ∧ flatten out = t ∧ detached out ∧
    (roots out).Nodup ∧ (roots out).length = vs.length ∧
    bill.ids.Nodup ∧ (reclaim bill).Nodup ∧
    ∀ i ∈ reclaim bill, i ∉ bill.named ∧ i ∉ bill.ids := by
  have real := (reads inv).mp ok
  obtain ⟨same,nd,size,ids,_,clean⟩ := scratch (accepted inv real done) (fun _ => true) first
  exact ⟨real,same,forwarding ..,nd,by simpa [receipt,Scratch.ids] using size,ids,clean⟩

-- Raw target operations have no ticket type, borrow information or
-- permission tests. The named sites and epochs in the logical state
-- remain ghost data for the postcondition. Lookup needs just the slot.
inductive Raw where
  | allocate (slot : Nat) (kind : ThorRegions.Kind) (data : List Int) (site : Option Site)
  | access (slot first size : Nat) (write : Bool)
  | release (slot : Nat)
  | forward (slot : Nat) (site : Option Site)
  | resize (slot : Nat) (data : List Int)
  deriving DecidableEq

def address : Handle → Nat
  | .ticket v | .borrow v => v.slot

def lower : Action → Raw
  | .acquire i k xs n => .allocate i k xs n
  | .use v w => .access v.slot v.base v.size w
  | .drop v => .release (address v)
  | .move v n => .forward (address v) n
  | .resize v d => .resize (address v) d

def find (s : State) (i : Nat) := s.live.find? fun b => b.owner.slot == i

def target (s : State) : Raw → Option State
  | .allocate i k xs n =>
    some ⟨i::s.issued,⟨⟨i,0,k,0,xs.length,true⟩,xs,n⟩::s.live⟩
  | .access .. => some s
  | .release i => some {s with live := s.live.filter fun b => b.owner.slot != i}
  | .forward i n => (find s i).map fun b => renew s b b.data (n <|> b.named)
  | .resize i d => (find s i).map fun b => renew s b d b.named

theorem identified {s b} (inv : Good s) (mem : b ∈ s.live) :
    find s b.owner.slot = some b := by
  unfold find
  cases found : s.live.find? (fun x => x.owner.slot == b.owner.slot) with
  | none => have := List.find?_eq_none.mp found b mem; simp at this
  | some x =>
    have eq : x.owner.slot = b.owner.slot := by simpa using List.find?_some found
    exact congrArg some (ThorPermitContract.unique inv.1 (List.mem_of_find?_eq_some found) mem eq)

theorem erased {s a t} (inv : Good s) (ok : step s a = some t) :
    target s (lower a) = some t := by
  cases a with
  | acquire =>
    simp only [step] at ok
    split at ok <;> first | contradiction | exact ok
  | use => simp [step] at ok; rw [← ok.2]; rfl
  | drop =>
    simp only [step,Option.map_eq_some_iff] at ok
    obtain ⟨_,hit,rfl⟩ := ok
    obtain ⟨_,rfl⟩ := exactOwner hit
    rfl
  | move | resize =>
    simp only [step,Option.map_eq_some_iff] at ok
    obtain ⟨_,hit,rfl⟩ := ok
    obtain ⟨mem,rfl⟩ := exactOwner hit
    simp [lower,target,address,identified inv mem]

inductive Slots where
  | plain
  | cell (slot : Nat) (children rest : Slots)
  deriving DecidableEq

def untag : Returned → Slots
  | .scalar => .plain
  | .node h l r => .cell (address h) (untag l) (untag r)

def unpack (s : State) : Slots → Option Tree
  | .plain => some .nil
  | .cell i a b => do
    let block ← find s i
    return .node block.data (← unpack s a) (← unpack s b)

theorem untagged {s r vs t} (inv : Good s) (shape : Realizes s r vs t) :
    unpack s (untag r) = some t := by
  induction shape with
  | scalar => rfl
  | node mem _ _ a b => simp [untag,address,unpack,identified inv mem,a,b]

-- A repeated occurrence of a local owner is legal in a pure result.
-- Its first occurrence can be detached. Subsequent occurrences need
-- independent backing. No view can enter this step (collect runs first).
def route (copies : Bool) (issued : List Nat) : List Nat → List Ref → List Ref → Bool
  | _,[],[] => true
  | seen,v::vs,w::ws =>
    (if v.slot ∈ seen then
       copies && decide (w.slot ∉ issued ∧ w = {v with slot := w.slot,epoch := 0})
     else decide (w = v)) &&
    route copies issued (v.slot::seen) vs ws
  | _,_,_ => false

def flags : List Nat → List Ref → List Bool
  | _,[] => []
  | seen,v::vs => decide (v.slot ∉ seen) :: flags (v.slot::seen) vs

theorem planned {copies issued seen vs ws} (ok : route copies issued seen vs ws) :
    vs.length = ws.length ∧ (∀ v ∈ vs, v.slot ∈ seen ∨ v.slot ∈ ws.map Ref.slot) ∧
    (∀ w ∈ ws, w ∈ vs ∨ (copies ∧ w.slot ∉ issued ∧ w.epoch = 0)) := by
  induction vs generalizing seen ws with
  | nil => cases ws <;> simp [route] at ok ⊢
  | cons v vs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      simp only [route,Bool.and_eq_true] at ok
      obtain ⟨len,old,new⟩ := ih ok.2
      have status := ok.1
      by_cases repeated : v.slot ∈ seen
      · simp only [repeated,ite_true,Bool.and_eq_true,decide_eq_true_eq] at status
        have epoch : w.epoch = 0 := congrArg Ref.epoch status.2.2
        simp only [List.map_cons,List.length_cons,List.mem_cons] at *
        grind
      · simp only [repeated,ite_false,decide_eq_true_eq] at status
        subst w
        simp only [List.map_cons,List.length_cons,List.mem_cons] at *
        grind

theorem uniqueFlags {vs : List Ref} {seen : List Nat}
    (nd : ((vs.map Ref.slot) ++ seen).Nodup) : flags seen vs = List.replicate vs.length true := by
  induction vs generalizing seen with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.cons_append,List.nodup_cons,List.mem_append,not_or] at nd
    have nodup : (vs.map Ref.slot ++ v.slot::seen).Nodup := by
      rw [List.nodup_append] at nd ⊢
      grind
    simp [flags,nd.1.2,ih nodup,List.replicate_succ]

def mask (vs : List Ref) (first : Nat) (i : Nat) :=
  (flags [] vs)[i-first]?.getD false

def marks : ThorStorage.Layout → List Bool
  | .nil => []
  | .block _ take _ a b => take :: (marks a ++ marks b)

theorem marked (take t first) : marks (promote take t first) =
    (List.range' first (count t)).map take := by
  suffices markedRoots : ∀ v, marks (promote take v first) =
      (roots (promote take v first)).map take by
    rw [markedRoots,(ThorStorage.rebuild ..).2]
  intro v
  induction v generalizing first with
  | nil => rfl
  | node xs a b ia ib => simp [promote,marks,roots,ia,ib]

theorem flagsLength (seen vs) : (flags seen vs).length = vs.length := by
  induction vs generalizing seen with
  | nil => rfl
  | cons v vs ih => simp [flags,ih]

theorem occurrences {s r vs t} (shape : Realizes s r vs t) (first) :
    marks (promote (mask vs first) t first) = flags [] vs := by
  rw [marked]
  have len := (payload shape).1
  apply List.ext_getElem
  · simp [flagsLength,len]
  · intro i h hi
    simp [mask,List.getElem?_eq_getElem hi]

theorem anonymous {s vs} (paidAll : due s vs = none) (t) :
    ∀ i ∈ reclaim (receipt s vs t), i ∉ (receipt s vs t).named ∧ i ∉ (receipt s vs t).ids := by
  intro i mem
  have notSent := of_decide_eq_true (List.mem_filter.mp mem).2
  refine ⟨?_,notSent⟩
  intro named
  obtain ⟨b,hit,rfl⟩ := List.mem_map.mp named
  have live := List.mem_filter.mp hit
  have yes := List.find?_eq_none.mp paidAll b live.1
  simp [live.2] at yes
  exact notSent (by simpa [receipt,Scratch.ids,Function.comp_def] using yes)

end ThorPermitOwners
