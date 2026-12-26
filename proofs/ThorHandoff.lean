import ThorLive

/- Normal return promotes the final *occurrences* of a checked result.
   Scratch tickets are private to the current call. Borrowed views cannot
   become scratch owners even when the numeric slot happens to match.
   A fatal allocator trap is not a normal return or a rollback promise. -/
namespace ThorHandoff
open ThorLive
open ThorStorage (Tree Layout count promote roots flatten)

inductive Result where
  | nil
  | node (owner : View) (children next : Result)
  deriving DecidableEq, Repr

def occurrences : Result → List View
  | .nil => []
  | .node v children rest => v :: (occurrences children ++ occurrences rest)

def snapshot (scratch : Heap) : Result → Option Tree
  | .nil => some .nil
  | .node v a b => do
    let src ← owner scratch v
    return .node src.data (← snapshot scratch a) (← snapshot scratch b)

theorem all_live {scratch value tree} (ok : snapshot scratch value = some tree) :
    ∀ v ∈ occurrences value, v.whole = true ∧ (scratch v.ticket).isSome := by
  induction value generalizing tree with
  | nil => simp [occurrences]
  | node v a b left right =>
    simp [snapshot, Option.bind_eq_some_iff] at ok
    obtain ⟨block,own,x,ha,y,hb,_⟩ := ok
    simp [occurrences]
    refine ⟨?_,fun v h => h.elim (left ha v) (right hb v)⟩
    simp [owner,guard,Option.bind_eq_some_iff] at own
    obtain ⟨whole,live,_⟩ := own
    exact ⟨whole,by simp [live]⟩

def discharge (scratch : Heap) (named : List Nat) (result : Result) :=
  named.all fun i => (scratch i).isNone || (occurrences result).any (·.ticket == i)

theorem obligation {scratch named result i} (ok : discharge scratch named result = true)
    (due : i ∈ named) (live : (scratch i).isSome) :
    ∃ v ∈ occurrences result, v.ticket = i := by
  have h := List.all_eq_true.mp ok i due
  cases eq : scratch i <;> simp_all

-- The first compatible, whole scratch allocation can be detached. Further
-- occurrences need separate storage, even for the same payload and root.
def detachable (scratch : Heap) (backing dst : Nat) (vs : List View) (i : Nat) :=
  match vs[i]? with
  | none => false
  | some v => backing == dst && (owner scratch v).any (fun (b : Block) => b.allocator == backing && !b.data.isEmpty) &&
              !(vs.take i).any (·.ticket == v.ticket)

theorem at_most_once {h a b vs i j v w}
    (earlier : vs[i]? = some v) (later : vs[j]? = some w)
    (lt : i < j) (same : v.ticket = w.ticket) :
    detachable h a b vs j = false := by
  have member : v ∈ vs.take j := List.mem_of_getElem? (i := i) (by
    rw [List.getElem?_take]
    simp [lt,earlier])
  have hit : (vs.take j).any (·.ticket == w.ticket) :=
    List.any_eq_true.mpr ⟨v,member,by simp [same]⟩
  simp [detachable,later,hit]

def send (h : Heap) (named : List Nat) (v : Result) (backing dst start : Nat) : Option Layout := do
  guard (discharge h named v)
  let t ← snapshot h v
  let eligible := detachable h backing dst (occurrences v)
  return promote (fun i => eligible (i-start)) t start

theorem transferred {h named v backing dst start l}
    (ok : send h named v backing dst start = some l) :
    snapshot h v = some (flatten l) ∧ discharge h named v ∧
    roots l = List.range' start (count (flatten l)) ∧ (roots l).Nodup := by
  simp [send,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨met,t,ht,rfl⟩ := ok
  let pick := fun i => detachable h backing dst (occurrences v) (i-start)
  obtain ⟨flat,rs⟩ := ThorStorage.rebuild pick t start
  change snapshot h v = some (flatten (promote pick t start)) ∧ _
  rw [flat]
  exact ⟨ht,met,rs,ThorStorage.distinct ..⟩

-- No returned path may point to an allocation already freed by a defer.
theorem invalidated {h named v src dst start u}
    (edge : u ∈ occurrences v) (gone : h u.ticket = none) :
    send h named v src dst start = none := by
  cases eq : send h named v src dst start with
  | none => rfl
  | some l =>
    have live := (all_live (transferred eq).1 u edge).2
    simp [gone] at live

-- Commit result blocks atomically to the caller's abstract heap. The
-- staging trace also represents APIs which explicitly clean a partial
-- prefix on recoverable failure. Fatal failure never publishes a result.
def rows : Tree → List (List Int)
  | .nil => []
  | .node xs a b => xs :: (rows a ++ rows b)

theorem row_count (t : Tree) : (rows t).length = count t := by
  induction t <;> simp_all [rows,count] <;> omega

def backing (a : Nat) (xs : List Int) : Block := ⟨xs,a,true⟩

def reserve (a start : Nat) : List (List Int) → List Patch
  | [] => []
  | xs :: tail => (start,some (backing a xs)) :: reserve a (start+1) tail

def publish (a : Nat) (l : Layout) : List Patch :=
  (roots l).zip ((rows (flatten l)).map fun xs => some (backing a xs))

theorem reserved (a i : Nat) (vs : List (List Int)) :
    (List.range' i vs.length).zip (vs.map fun xs => some (backing a xs)) = reserve a i vs := by
  induction vs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [List.range'_succ,reserve,ih]

theorem published {h named v a b i l} (ok : send h named v a b i = some l) :
    publish b l = reserve b i (rows (flatten l)) := by
  unfold publish
  rw [(transferred ok).2.2.1,← row_count,reserved]

theorem unchanged (h : Heap) (a i j : Nat) (before : j < i) (vs : List (List Int)) :
    install h (reserve a i vs) j = h j := by
  induction vs generalizing i h with
  | nil => rfl
  | cons x xs ih =>
    change install (put h (i,some (backing a x))) (reserve a (i+1) xs) j = h j
    rw [ih _ _ (by omega)]
    simp [put,Nat.ne_of_lt before]

theorem present (h : Heap) (a i j : Nat) (vs : List (List Int)) (xs : List Int)
    (atIndex : vs[j]? = some xs) :
    install h (reserve a i vs) (i+j) = some (backing a xs) := by
  induction vs generalizing h i j with
  | nil => simp at atIndex
  | cons x tail ih =>
    change install (put h (i,some (backing a x))) (reserve a (i+1) tail) _ = _
    cases j with
    | zero =>
      simp at atIndex
      rw [unchanged _ _ _ _ (by omega)]
      simp [put,atIndex]
    | succ j =>
      rw [show i+j.succ = (i+1)+j by omega]
      exact ih _ _ _ (by simpa using atIndex)

inductive Outcome where
  | complete (writes : List Patch)
  | rollback (dropOrder : List Nat)
  | trap
  deriving DecidableEq, Repr

def stage (recoverable : Bool) (a first capacity : Nat) (vs : List (List Int)) : Outcome :=
  if vs.length ≤ capacity then .complete (reserve a first vs)
  else if recoverable then .rollback (List.range' first capacity).reverse
  else .trap

def acquire (recoverable : Bool) (a i : Nat) (saved : List Nat) :
    Nat → List (List Int) → Outcome
  | _,[] => .complete []
  | 0,_::_ => if recoverable then .rollback saved else .trap
  | n+1,x::xs =>
    match acquire recoverable a (i+1) (i::saved) n xs with
    | .complete ps => .complete ((i,some (backing a x))::ps)
    | fail => fail

theorem partial_build (recoverable : Bool) (a i : Nat) (saved : List Nat) (n : Nat)
    (vs : List (List Int)) :
    acquire recoverable a i saved n vs =
      if vs.length ≤ n then .complete (reserve a i vs)
      else if recoverable then .rollback ((List.range' i n).reverse ++ saved) else .trap := by
  induction vs generalizing i n saved with
  | nil => simp [acquire,reserve]
  | cons x xs ih =>
    cases n with
    | zero => simp [acquire]
    | succ n =>
      simp [acquire,ih,reserve,List.range'_succ]
      by_cases fits : xs.length ≤ n <;> cases recoverable <;> simp [fits]
theorem allocation (recoverable a i n xs) :
    acquire recoverable a i [] n xs = stage recoverable a i n xs := by
  simp [partial_build,stage]

end ThorHandoff
