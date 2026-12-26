import ThorHelperEffects

/- One resolved iteration stream per evaluated source. A visit can
   dereference current storage or yield a snapshotted element. Results
   are shallow values. Map and set observability is via lookup. -/
namespace ThorHelperCollect
open ThorHelperEffects
variable {W A K V : Type}

structure Loop (W A V : Type) where
  input : Act W (List (Act W A))
  guard : A → Act W Bool
  produce : A → Act W (List V)
  top : Option Nat
  invalid : Nat

def item (l : Loop W A V) (read : Act W A) : Act W (List V) :=
  fun w => bind (read w) fun a u => bind (l.guard a u) fun accept v =>
    if accept then l.produce a v else .ok v []

def invoke (l : Loop W A V) (read : Act W A) : Act W (List V) :=
  fun w => match read w with
  | .ok u a =>
    match l.guard a u with
    | .ok v true => l.produce a v
    | .ok v false => .ok v []
    | .leave n v => .leave n v
    | .diverge v => .diverge v
  | .leave n u => .leave n u
  | .diverge u => .diverge u

theorem visit (l : Loop W A V) : invoke l = item l := by
  funext f w
  unfold invoke item
  cases f w with
  | ok u a =>
    simp only [ThorHelperEffects.bind]
    cases l.guard a u with
    | ok v b => cases b <;> rfl
    | _ => rfl
  | _ => rfl

def spec (l : Loop W A V) : Act W (List V) :=
  fun w => bind (l.input w) fun xs u =>
    if l.top.all (fun t => (List.range xs.length).all (· ≤ t))
    then join (xs.map (item l)) u else .leave (failureCode l.invalid) u

def execute (l : Loop W A V) : Act W (List V) :=
  fun w => bind (l.input w) fun xs u =>
    if l.top.all (ThorHelpers.fits xs.length)
    then push (xs.map (invoke l)) [] u else .leave (failureCode l.invalid) u

theorem comprehension (l : Loop W A V) : execute l = spec l := by
  funext w
  simp only [execute,spec,visit,stream]
  congr 1
  funext xs u
  cases l.top <;> simp [ThorHelpers.loop_type,List.all_eq_true]

def pair (key : Act W K) (value : Act W V) : Act W (List (K × V)) :=
  fun w => bind (key w) fun k u => bind (value u) fun v s => .ok s [(k,v)]

theorem entry {key : Act W K} {value : Act W V} {w u k}
    (e : key w = .ok u k) :
    pair key value w = bind (value u) (fun v s => .ok s [(k,v)]) := by
  rw [pair,e]
  rfl

def lookup [DecidableEq K] (k : K) (edits : List (K × V)) :=
  (edits.reverse.lookup k)

def insert [DecidableEq K] (m : K → Option V) (kv : K × V) :=
  fun k => if k = kv.1 then some kv.2 else m k

theorem dictionary [DecidableEq K] (k : K) (edits : List (K × V)) (m : K → Option V) :
    edits.foldl insert m k = (lookup k edits).or (m k) := by
  induction edits generalizing m with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,ih]
    simp only [lookup,List.reverse_cons,List.lookup_append]
    rcases p with ⟨x,y⟩
    cases ps.reverse.lookup k <;> simp [Option.or,insert,List.lookup]
    by_cases h : k = x
    · simp [h]
    · simp [h,show (k == x) = false by simp [h]]

theorem last [DecidableEq K] (k : K) (v : V) (edits : List (K × V)) :
    lookup k (edits ++ [(k,v)]) = some v := by simp [lookup]

theorem membership [DecidableEq K] (k : K) (edits : List K) :
    lookup k (edits.map (fun x => (x,()))) = some () ↔ k ∈ edits := by
  rw [lookup,← List.map_reverse,← List.mem_reverse (as := edits)]
  generalize edits.reverse = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : k = a
    · simp [h]
    · simp [List.lookup,show (k == a) = false by simp [h],h,ih]


-- Constructor failure releases just the outer buffer, never borrowed
-- elements. Allocation outcomes are in evaluation order, one per
-- append or map entry (including duplicate keys and spread inserts).
inductive Build (V : Type) where
  | ok (xs : List V)
  | failed (index : Nat) (released : List V)
  deriving DecidableEq

def fill (rev : List V) : List (V × Bool) → Build V
  | [] => .ok rev.reverse
  | (x,true)::xs => fill (x::rev) xs
  | (_,false)::_ => .failed rev.length rev.reverse

theorem acceptedPrefix (xs rev : List V) (ys) :
    fill rev (xs.map (·,true) ++ ys) = fill (xs.reverse ++ rev) ys := by
  induction xs generalizing rev with
  | nil => rfl
  | cons x xs ih => simp [fill,ih]

theorem failure (xs : List V) (x ys) :
    fill [] (xs.map (·,true) ++ (x,false)::ys) = .failed xs.length xs := by
  simp [acceptedPrefix,fill]

theorem success (xs : List V) :
    fill [] (xs.map (·,true)) = .ok xs := by
  simpa [fill] using acceptedPrefix xs [] []

end ThorHelperCollect
