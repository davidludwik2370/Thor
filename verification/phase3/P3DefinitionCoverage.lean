import P3SameProject

/- Distinguish a proof left for later from an actual missing language
   definition. Decide whether the open remainder can change the answer.
   This test does not assume any successful compiler invocation. -/
namespace Production.Standard.Reviewed.Coverage
open PartC
open ThorShipReads (World)
open Packages
set_option autoImplicit false

inductive Origin where
  | scalar | block | calls | package | rows | query | missing | worker | numbers | remainder
  deriving DecidableEq, Repr

def afterWalk (w : World) (c : Packages.Context) (dir : String) : Option Physical.Walk → Origin
  | none => .remainder
  | some q =>
    if q.pending.isEmpty then
      let paths := ThorShipReads.run w (bindings q.visited)
      if (linked c dir q paths).isSome then .package
      else if (Contracts.Rows.Caller.derive c dir q).isSome then .rows
      else if (Query.rejection c q paths).isSome then .query else .remainder
    else
      match Missing.source c q.sources with
      | none => .remainder
      | some edges =>
        match ThorShipReads.run w (Missing.first edges) with
        | some (some _) => .missing
        | _ => .remainder

def determined {α : Type 1} (origin : Origin) (use rest : α → Option Decision) :=
  if origin = .remainder then ∀ r, use r = rest r else ∀ r s, use r = use s

theorem walk (w : World) (c : Packages.Context) (dir : String) (q : Option Physical.Walk) :
    determined (afterWalk w c dir q)
      (fun r => Flow.resolve w [] (finish c dir r q)) (Flow.resolve w []) := by
  cases q with
  | none => simp [determined,afterWalk,finish]
  | some q =>
    cases pending : q.pending.isEmpty with
    | true =>
      simp only [determined,afterWalk,finish,pending,↓reduceIte,observed]
      cases linked c dir q (ThorShipReads.run w (bindings q.visited)) <;>
        simp [Contracts.Rows.Caller.dispatch, Query.fallback]
      cases Contracts.Rows.Caller.derive c dir q <;> cases Query.rejection c q
        (ThorShipReads.run w (bindings q.visited)) <;> simp
    | false =>
      simp only [determined,afterWalk,finish,pending,Bool.false_eq_true,↓reduceIte]
      cases edge : Missing.source c q.sources with
      | none => simp
      | some edges =>
        simp only [observed]
        cases ThorShipReads.run w (Missing.first edges) with
        | none => simp
        | some e => cases e <;> simp

-- A finite probe may be inconclusive. It may never convert an unfinished
-- dependency walk into a claim that another language rule is needed.
def coreProbe (w : World) (p : Platform) (i : Origins.Prepared) (n : Nat) : Option Origin := do
  if (Reference.readFile p i).isSome then return .scalar
  if (Blocks.recognize p i).isSome then return .block
  if (Calls.recognize p i).isSome then return .calls
  let some e := i.entries.head? | return .remainder
  if !(admits p i) then return .remainder
  let c := context p i
  let q := Discovery.after w (requests c) i.root n
  guard (q.pending.isEmpty || (ThorShipReads.run w (Physical.advance (requests c) q)).isNone)
  return afterWalk w c e.dir (some q)

theorem coreChecked {w p i n o} (hit : coreProbe w p i n = some o) :
    determined o (fun more => decideSource more p w i)
      (fun more => Flow.resolve w [] (Workers.extend (Numbers.extend more) p i)) := by
  unfold coreProbe at hit
  simp only [decideSource,Blocks.extend,Calls.extend,Packages.extend]
  cases r : Reference.readFile p i with
  | some f => simp [r] at hit; subst o; simp [determined]
  | none =>
    cases b : Blocks.recognize p i with
    | some s => simp [r,b] at hit; subst o; simp [determined]
    | none =>
      cases d : Calls.recognize p i with
      | some fs => simp [r,b,d] at hit; subst o; simp [determined]
      | none =>
        cases e : i.entries.head? with
        | none => simp [r,b,d,e] at hit; subst o; simp [determined]
        | some entry =>
          cases a : admits p i with
          | false => simp [r,b,d,e,a] at hit; subst o; simp [determined]
          | true =>
            simp [r,b,d,e,a,guard] at hit
            split at hit <;> try contradiction
            rename_i halt
            obtain rfl := Option.some.inj hit
            have stop := Discovery.atDepth (n := n) (root := i.root) (w := w)
              (follow := requests (context p i)) rfl halt
            simp only [↓reduceIte,Flow.resolve,stop]
            have exactAnswer := walk w (context p i) entry.dir
              (some (Discovery.after w (requests (context p i)) i.root n))
            unfold determined at *
            split at exactAnswer <;> rename_i branch <;> simp only [branch,↓reduceIte]
            · exact fun more => exactAnswer (Workers.extend (Numbers.extend more) p i)
            · exact fun more more' => exactAnswer (Workers.extend (Numbers.extend more) p i) (Workers.extend (Numbers.extend more') p i)

-- Keep the earlier reader's priority. Extensions only get a completed
-- remainder. This is also the order used in the actual source book.
def refineOrigin (p : Platform) (i : Origins.Prepared) (o : Origin) :=
  if o ≠ .remainder then o
  else if (Workers.recognize p i).isSome then .worker
  else if (Numbers.readSource p i).isSome then .numbers else .remainder

def probe (w : World) (p : Platform) (i : Origins.Prepared) (n : Nat) :=
  (coreProbe w p i n).map (refineOrigin p i)

theorem checked {w p i n o} (hit : probe w p i n = some o) :
    determined o (fun more => decideSource more p w i)
      (fun more => Flow.resolve w [] (more p i)) := by
  obtain ⟨earlier,raw,rfl⟩ := Option.map_eq_some_iff.mp hit
  have core := coreChecked raw
  by_cases h : earlier = .remainder
  · subst earlier
    simp only [determined,↓reduceIte] at core
    cases found : Workers.recognize p i with
    | none =>
      cases seen : Numbers.readSource p i with
      | none =>
        simp [refineOrigin,determined,found,seen]
        intro more
        simpa [Workers.extend,Numbers.extend,found,seen] using core more
      | some runtime =>
        simp [refineOrigin,determined,found,seen]
        intro first second
        rw [core first,core second]
        simp [Workers.extend,Numbers.extend,found,seen]
    | some program =>
      simp [refineOrigin,determined,found]
      intro first second
      rw [core first,core second]
      simp [Workers.extend,found]
  · simpa [refineOrigin,determined,h] using core

def Fixed (env : Scope.Equipment) (p : Platform) (x : Input) :=
  ∀ first second, standard env first p x = standard env second p x

variable {env : Scope.Equipment} {p : Platform} {x : Input} {i : Origins.Prepared}
variable {n : Nat} {o : Origin}

theorem delegated (entry : Scope.Entry env p x i)
    (hit : probe (Physical.effective x) p (canonical i) n = some .remainder) (more) :
    standard env more p x =
      (Flow.resolve (Physical.effective x) [] (more p (canonical i))).map (i.settings p,·) := by
  rw [atEntry entry]
  have fact := checked hit
  simp only [determined,↓reduceIte] at fact
  rw [fact more]

-- Two arbitrary causes suffice to separate the open interpretations.
-- No assumption that either is an intended compiler error.
theorem exactTest (entry : Scope.Entry env p x i)
    (hit : probe (Physical.effective x) p (canonical i) n = some o) :
    Fixed env p x ↔ o ≠ .remainder := by
  constructor
  · rintro fixed rfl
    let c : Cause := ⟨"","",("",0,0),[]⟩
    have differ := fixed (fun _ _ => .reject c []) (fun _ _ => .reject c [c])
    rw [delegated entry hit,delegated entry hit] at differ
    cases Option.some.inj differ
  · intro fixed first second
    have fact := checked hit
    simp only [determined,fixed,↓reduceIte] at fact
    rw [atEntry entry,atEntry entry,fact first second]

-- Using a larger depth can never change whether more definitions
-- are needed once the probe gave a conclusive answer.
theorem consistent (entry : Scope.Entry env p x i) {m other}
    (one : probe (Physical.effective x) p (canonical i) n = some o)
    (two : probe (Physical.effective x) p (canonical i) m = some other) :
    o ≠ .remainder ↔ other ≠ .remainder :=
  (exactTest entry one).symm.trans (exactTest entry two)

end Production.Standard.Reviewed.Coverage
