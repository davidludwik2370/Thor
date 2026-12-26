import SeqCapture

namespace Practical.Seq
set_option autoImplicit false
variable {A V S E X F : Type}

-- A destination projects an assigned value onto zero or more cells.
-- This permits blanks and partially overlapping writes. The cells are
-- stable for the lifetime of the assignment, not raw dangling pointers.
abbrev Patch (A V : Type) := A → Option V
def commit (h : A → V) (writes : List (Patch A V)) : A → V :=
  writes.foldl (fun mem w a => (w a).getD (mem a)) h

def latest (a : A) : List (Patch A V) → Option V
  | [] => none
  | w::ws => (latest a ws).or (w a)

theorem last_write (ws : List (Patch A V)) (h : A → V) (a : A) :
    commit h ws a = (latest a ws).getD (h a) := by
  induction ws generalizing h with
  | nil => rfl
  | cons w ws ih =>
    change commit (fun b => (w b).getD (h b)) ws a = _
    rw [ih, latest]
    cases latest a ws <;> rfl

theorem overlap (before middle after : List (Patch A V)) (one two : Patch A V)
    (h : A → V) (a : A) (v : V) (hit : two a = some v)
    (keep : ∀ w ∈ after, w a = none) :
    commit h (before ++ [one] ++ middle ++ two :: after) a = v := by
  have rest : latest a after = none := by
    induction after with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.forall_mem_cons] at keep
      rw [latest, ih keep.2, keep.1]
      rfl
  rw [show commit h (before ++ [one] ++ middle ++ two::after) =
      commit (commit h (before ++ [one] ++ middle)) (two::after) by
        simp [commit, List.foldl_append]]
  rw [last_write, latest, rest, hit]
  rfl

def transfer (dst : S → V → Patch A V) (rhs : S → S × V) (heap : S → A → V) (s : S) :=
  let saved := dst s
  let (t,v) := rhs s
  commit (heap t) [saved v]

theorem saved (dst : S → V → Patch A V) (rhs : S → S × V) (heap : S → A → V)
    (s t : S) (v : V) (a : A) (run : rhs s = (t,v)) :
    transfer dst rhs heap s a = (dst s v a).getD (heap t a) := by
  simp [transfer, run, commit]

abbrev Place (A V : Type) := V → Patch A V

def assign (lhs : List (Op S E X (Place A V))) (rhs : List (Op S E X V))
    (heap : S → A → V) (s : S) :=
  let l := loop lhs 0 s [] []
  match l.result with
  | .inl _ => none
  | .inr ds =>
    let r := loop rhs lhs.length l.state [] []
    match r.result with
    | .inl _ => none
    | .inr vs =>
      if ds.length = vs.length then
        some (l.calls ++ r.calls, commit (heap r.state) (ds.zipWith (fun (d : Place A V) v => d v) vs))
      else none

theorem assignment {lhs : List (Op S E X (Place A V))} {rhs : List (Op S E X V)}
    {s t u : S} {ds vs ls rs} (heap : S → A → V)
    (left : source lhs 0 s = ⟨t,ls,.inr ds⟩)
    (right : source rhs lhs.length t = ⟨u,rs,.inr vs⟩)
    (arity : lhs.length = rhs.length) :
    assign lhs rhs heap s =
    some (ls ++ rs, fun a => (latest a (ds.zipWith (fun (d : Place A V) v => d v) vs)).getD (heap u a)) := by
  have l := positions lhs 0 s
  have r := positions rhs lhs.length t
  simp [left, right] at l r
  have eq : ds.length = vs.length := by rw [l.2.2,r.2.2,arity]
  simp [assign,captured,left,right,eq]
  funext a
  exact last_write _ _ _

theorem no_commit {lhs : List (Op S E X (Place A V))} {rhs : List (Op S E X V)}
    {s t : S} {ds ls x} (heap : S → A → V)
    (left : source lhs 0 s = ⟨t,ls,.inr ds⟩)
    (out : (source rhs lhs.length t).result = .inl x) :
    assign lhs rhs heap s = none := by
  simp [assign, captured, left, out]

-- Materialize the callee before evaluating any argument. The continuation
-- can inspect the post-argument state, including a changed callback table.
def dispatch (pick : S → S × List E × F) (args : List (Op S E X V))
    (call : F → List V → S → S × List E × Sum X V) (s : S) :=
  let (h,start,key) := pick s
  let r := loop args 0 h [] []
  let log := start ++ r.calls.flatMap Prod.snd
  match r.result with
  | .inl x => (r.state, log, Sum.inl x)
  | .inr vs =>
    let (t,es,out) := call key vs r.state
    (t, log ++ es, out)

theorem target (pick : S → S × List E × F) (args : List (Op S E X V))
    (call : F → List V → S → S × List E × Sum X V) (s h t : S) (start es : List E)
    (key : F) (vs : List V) (out : Sum X V)
    (read : pick s = (h,start,key)) (got : (source args 0 h).result = .inr vs)
    (done : call key vs (source args 0 h).state = (t,es,out)) :
    dispatch pick args call s = (t, start ++ (source args 0 h).calls.flatMap Prod.snd ++ es,out) := by
  simp [dispatch, read, captured, got, done]

theorem cancelled (pick : S → S × List E × F) (args : List (Op S E X V))
    (call : F → List V → S → S × List E × Sum X V) (s h : S) (start : List E)
    (key : F) (x : X) (read : pick s = (h,start,key))
    (got : (source args 0 h).result = .inl x) :
    dispatch pick args call s =
      ((source args 0 h).state, start ++ (source args 0 h).calls.flatMap Prod.snd,.inl x) := by
  simp [dispatch, read, captured, got]

def short (onValue : Bool) (p q : Op S E X Bool) : Op S E X Bool := fun s =>
  match p s with
  | (t,es,.inr b) =>
    if b = onValue then
      let (u,fs,v) := q t
      (u,es ++ fs,v)
    else (t,es,.inr b)
  | (t,es,.inl x) => (t,es,.inl x)

theorem lazy_skip (onValue : Bool) (p q : Op S E X Bool) (s : S)
    (skip : (p s).2.2 ≠ .inr onValue) : short onValue p q s = p s := by
  obtain ⟨t,es,r,h⟩ : ∃ t es r, p s = (t,es,r) := ⟨_,_,_,rfl⟩
  cases r <;> simp [short, h] at skip ⊢
  simp [skip]

theorem lazy_run (onValue : Bool) (p q : Op S E X Bool) (s t : S)
    (es : List E) (take : p s = (t,es,.inr onValue)) :
    short onValue p q s = ((q t).1, es ++ (q t).2.1, (q t).2.2) := by
  simp [short, take]

end Practical.Seq
