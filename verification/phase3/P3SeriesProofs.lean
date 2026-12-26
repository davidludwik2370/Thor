import P3CallSteps

namespace Production.Standard.Calls.Series
open PartC
set_option autoImplicit false

theorem allInputs (identity : Bool) (xs : List Bool) :
    reduceValues (.logical identity) (xs.map Datum.flag) =
      some (.flag (ThorCollections.stop identity xs)) := by
  have flags : (xs.map Datum.flag).mapM Datum.truth = some xs := by
    induction xs with
    | nil => rfl
    | cons b bs ih => simp [Datum.truth,ih]
  simp [reduceValues,flags]

theorem returnsIdentity (identity : Bool) (xs : List Bool) :
    reduceValues (.logical identity) (xs.map Datum.flag) = some (.flag identity) ↔
      ∀ v ∈ xs, v = identity := by
  rw [allInputs]
  simp [ThorCollections.short]

-- Consume every actual, even when the first one decides the result.
-- An empty reduction leaves previous operands untouched.
theorem eager (s : State) (tail : List Step) (pending : List (Site × Site))
    (outer : List Scope) (fs : Package) (vs : List Datum) (identity : Bool) (xs : List Bool)
    (stack : s.frame.stack = (xs.map Datum.flag).reverse ++ vs) :
    advance s (.reduce (.logical identity) xs.length []) tail pending outer fs =
      some (.advance none none
        ⟨{s.frame with scopes := ⟨tail,pending⟩ :: outer, stack := .flag (ThorCollections.stop identity xs) :: vs},s.saved⟩) := by
  have len : (xs.map Datum.flag).reverse.length = xs.length := by simp
  have take : (s.frame.stack.take xs.length).reverse = xs.map Datum.flag := by
    rw [stack,← len,List.take_left,List.reverse_reverse]
  have drop : s.frame.stack.drop xs.length = vs := by rw [stack,← len,List.drop_left]
  have fits : xs.length ≤ s.frame.stack.length := by simp [stack]
  simp only [advance,take,drop,fits,allInputs]
  rfl

theorem insertPerm (x : Word) (xs : List Word) :
    (insert x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a more ih =>
    rw [insert]
    split
    · exact List.Perm.refl _
    · exact (ih.cons a).trans (List.Perm.swap x a more)

theorem insertOrdered (x : Word) (xs : List Word)
    (ordered : xs.Pairwise (fun a b => a.toInt ≤ b.toInt)) :
    (insert x xs).Pairwise (fun a b => a.toInt ≤ b.toInt) := by
  induction xs with
  | nil => simp [insert]
  | cons a more ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ordered
    rw [insert]
    split
    · rename_i first
      refine List.pairwise_cons.mpr ⟨?_,ordered⟩
      intro y hit
      rcases List.mem_cons.mp hit with rfl | h
      · exact first
      · exact Int.le_trans first (le y h)
    · rename_i later
      refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
      intro y hit
      rcases List.mem_cons.mp ((insertPerm x more).mem_iff.mp hit) with rfl | h
      · omega
      · exact le y h

theorem ordered (xs : List Word) :
    (sortedCopy xs).Perm xs ∧ (sortedCopy xs).Pairwise (fun a b => a.toInt ≤ b.toInt) := by
  induction xs with
  | nil => exact ⟨.refl _,.nil⟩
  | cons x more ih =>
    exact ⟨(insertPerm x _).trans (ih.1.cons x), insertOrdered x _ ih.2⟩

def signedLess (x y : Word) := decide (x.toInt < y.toInt)

theorem preserves (xs : List Word) :
    ThorCollections.orderedCopy signedLess xs (sortedCopy xs) = true := by
  have perm := (ordered xs).1.symm
  have order := (ordered xs).2
  simp only [ThorCollections.orderedCopy,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨perm,order.imp (by intro a b h; simpa [signedLess] using h)⟩

theorem sorted (xs : List Word) :
    xs.length = (sortedCopy xs).length ∧ (∀ x, xs.count x = (sortedCopy xs).count x) ∧
      (sortedCopy xs).Pairwise (fun x y => signedLess y x = false) :=
  ThorCollections.sorted _ _ _ (preserves xs)

variable {α : Type} (p : Site) (resume : List Step → List Datum → α)
  (c : Cursor) (vs : List Datum)

theorem nextRead (more : c.index * 8 < c.input.size) :
    scan p resume c .read vs =
      some (.load p c.input (c.index * 8) 8 "int"
        (fun v => visit p resume c vs (Pilot.decode v))) := by
  simp [scan,Nat.ne_of_lt more]

theorem invokeOnce (a : Arrow) (calls : c.op.callback = some a) (x : Word) :
    visit p resume c vs x =
      resume [.indirect p a false,.scan p c (.save x)] (.number x::.pointer c.target::vs) := by
  simp [visit,calls]

theorem mapped (map : c.op = .fmap) (w : Window) (target : c.output = some w)
    (x y : Word) :
    scan p resume c (.save x) (.number y::vs) =
      some (.store p w (c.index * 8) (Pilot.encode y)
        (resume [.scan p {c with index := c.index+1} .read] vs)) := by
  simp [scan,map,target]

theorem filtered (filter : c.op = .filter) (x : Word) (b : Bool) :
    scan p resume c (.save x) (.flag b::vs) =
      some (.advance none none (resume
        [.scan p {c with index := c.index+1,rev := if b then x::c.rev else c.rev} .read] vs)) := by
  cases b <;> simp [scan,filter]

theorem accumulated (sum : c.op = .sum) (x : Word) :
    visit p resume c vs x =
      resume [.scan p {c with index := c.index+1,total := c.total+x} .read] vs ∧
    (c.total+x).toInt = (c.total.toInt + x.toInt).bmod (2^64) := by
  exact ⟨by simp [visit,sum,Op.callback],BitVec.toInt_add _ _⟩

theorem slices (acc : Word) (xs ys : List Word) :
    ThorCollections.reduce (· + ·) acc (xs ++ ys) =
      ThorCollections.reduce (· + ·) (ThorCollections.reduce (· + ·) acc xs) ys :=
  ThorCollections.pieces _ _ _ _

end Production.Standard.Calls.Series
