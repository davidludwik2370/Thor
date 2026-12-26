import ThorProjectConfig

/- Source choice evaluates left to right. The target linearizes both
   arms with ordered tests. An unreachable test must not fail a build. -/
namespace ThorProjectChoice
open ThorProjectConfig

inductive Test where
  | os (name : String) | arch (name : String) | testing
  | defined (name : String)
  | config (name : String) (fallback expected : Value)
  | literal (v : Bool)
  | neg (x : Test) | both (x y : Test) | either (x y : Test)
  deriving DecidableEq

def kind : Value → Nat
  | .flag _ => 0 | .number _ => 1 | .text _ => 2

def eval (c : Config) : Test → Option Bool
  | .literal v => some v
  | .testing => some c.testing
  | .os n => some (n == c.os)
  | .arch n => some (n == c.arch)
  | .defined n => some (c.defines.reverse.lookup n).isSome
  | .config n d e =>
    let x := (c.defines.reverse.lookup n).getD d
    if kind x = kind d ∧ kind e = kind d then some (x == e) else none
  | .neg t => (!·) <$> eval c t
  | .both a b => (eval c a).bind fun v => if v then eval c b else some false
  | .either a b => (eval c a).bind fun v => if v then some true else eval c b

inductive Tree (α : Type) where
  | rows (xs : List α)
  | seq (a b : Tree α)
  | branch (cond : Test) (yes no : Tree α)
  deriving DecidableEq

def chosen (c : Config) : Tree α → Option (List α)
  | .rows xs => some xs
  | .seq a b => (chosen c a).bind fun xs => (chosen c b).map (xs ++ ·)
  | .branch t a b => (eval c t).bind fun v => if v then chosen c a else chosen c b

def potential : Tree α → List α
  | .rows xs => xs
  | .seq a b | .branch _ a b => potential a ++ potential b

abbrev Path := List (Test × Bool)
def enabled (c : Config) : Path → Option Bool
  | [] => some true
  | (t,b)::xs => (eval c t).bind fun x => if x = b then enabled c xs else some false

-- Keep an empty row for an empty arm so even a branch without exports
-- still checks its controlling condition.
def flatten : Tree α → List (Path × List α)
  | .rows xs => [([],xs)]
  | .seq a b => flatten a ++ flatten b
  | .branch t a b => (flatten a).map (fun p => ((t,true)::p.1,p.2)) ++
      (flatten b).map (fun p => ((t,false)::p.1,p.2))

def scan (c : Config) (xs : List (Path × List α)) : Option (List α) :=
  (xs.mapM fun p => (enabled c p.1).map fun hit => if hit then p.2 else []) |>.map List.flatten

theorem combine (c) (xs ys : List (Path × List α)) :
    scan c (xs ++ ys) = ((scan c xs).bind fun a => (scan c ys).map (a ++ ·)) := by
  unfold scan
  rw [List.mapM_append]
  generalize List.mapM (m := Option) (β := List α) _ xs = a
  generalize List.mapM (m := Option) (β := List α) _ ys = b
  cases a <;> cases b <;> simp

theorem gated (c t b) (xs : List (Path × List α)) (ne : xs ≠ []) :
    scan c (xs.map fun p => ((t,b)::p.1,p.2)) =
      (eval c t).bind (fun x => if x = b then scan c xs else some []) := by
  cases h : eval c t with
  | none => cases xs <;> simp_all [scan,enabled]
  | some v =>
    by_cases e : v = b
    · simp [scan,List.mapM_map,Function.comp_def,enabled,h,e]
    · clear ne
      induction xs with
      | nil => simp [scan]
      | cons x xs ih =>
        simp [scan,List.mapM_map,Function.comp_def,enabled,h,e] at ih ⊢
        obtain ⟨a,ha,hh⟩ := ih
        simpa [ha] using hh

theorem nonempty (t : Tree α) : flatten t ≠ [] := by
  induction t <;> simp_all [flatten]

theorem branches (c) (t : Tree α) : scan c (flatten t) = chosen c t := by
  induction t with
  | rows => simp [scan,flatten,chosen,enabled]
  | seq _ _ ha hb => rw [flatten,combine,ha,hb,chosen]
  | branch x a b ha hb =>
    rw [flatten,combine,gated _ _ _ _ (nonempty a),gated _ _ _ _ (nonempty b),ha,hb,chosen]
    cases eval c x with
    | none => rfl
    | some v => cases v <;> cases chosen c a <;> cases chosen c b <;> simp

theorem reservations (t : Tree α) : (flatten t).flatMap Prod.snd = potential t := by
  induction t <;> simp_all [flatten,potential,List.flatMap_map]


theorem override (c : Config) (n v) :
    eval {c with defines := c.defines ++ [(n,v)]} (.config n v v) = some true := by
  simp [eval]


theorem potential_member {c} {t : Tree α} {xs} (h : chosen c t = some xs) :
    xs ⊆ potential t := by
  induction t generalizing xs with
  | rows ds =>
    simp [chosen] at h
    subst xs
    exact List.Subset.refl _
  | seq a b ha hb =>
    simp [chosen,Option.bind_eq_some_iff] at h
    obtain ⟨as,u,bs,v,rfl⟩ := h
    intro x hx
    exact List.mem_append.mpr ((List.mem_append.mp hx).imp (@ha _ u x) (@hb _ v x))
  | branch k a b ha hb =>
    simp only [chosen,Option.bind_eq_some_iff] at h
    obtain ⟨v,_,e⟩ := h
    split at e
    · exact List.Subset.trans (ha e) (List.subset_append_left ..)
    · exact List.Subset.trans (hb e) (List.subset_append_right ..)

end ThorProjectChoice
