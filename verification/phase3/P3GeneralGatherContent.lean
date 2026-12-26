import P3GeneralGatherShape

/- Logical contents after each insertion that succeeds. Apply the
   inherited native key comparison for THIS operation. It may inspect
   backing storage, and equality of keys need not imply equality of
   their pointers. Never compare the entire stored representations. -/
namespace Production.Standard.General.Gather
open PartC
set_option autoImplicit false

section entries
variable {K V : Type}

def put (same : K → K → Bool) (key : K) (value : V) : List (K × V) → List (K × V)
  | [] => [(key,value)]
  | (old,data)::xs =>
    if same key old then (old,value)::xs else (old,data)::put same key value xs

def read (same : K → K → Bool) (key : K) (xs : List (K × V)) :=
  xs.find? fun e => same key e.1

-- map_entry preserves the stored key. Both operands have already
-- executed. Even a successful replacement only writes the value.
theorem representative (same : K → K → Bool) (key old : K) (value prior : V) (xs)
    (hit : same key old = true) :
    put same key value ((old,prior)::xs) = (old,value)::xs := by simp [put,hit]

theorem putKeys (same : K → K → Bool) (key : K) (value : V) (xs) :
    (put same key value xs).map Prod.fst =
      Table.Native.insert ⟨same,false⟩ key (xs.map Prod.fst) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    cases test : same key k <;> simp [put,Table.Native.insert,test,ih]

theorem hitValue (same : K → K → Bool) (key : K) (value : V) (xs)
    (selfMatch : same key key = true) :
    (read same key (put same key value xs)).map Prod.snd = some value := by
  induction xs with
  | nil => simp [read,put,selfMatch]
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    cases test : same key k <;> simp [read,put,test] at ih ⊢
    exact ih

theorem missed (same : K → K → Bool) (key : K) (value : V) (xs)
    (miss : read same key xs = none) : put same key value xs = xs ++ [(key,value)] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    cases test : same key k <;> simp [read,test] at miss
    simp [put,test,ih (by simpa [read] using miss)]

-- For ordinary equivalence classes the general insertion law reduces
-- to the same last-value result as the previously checked integer rule.
theorem lookupPut [DecidableEq K] (x : K) (v : V) (xs : List (K × V)) (q : K) :
    (put (fun a b => decide (a = b)) x v xs).lookup q =
      if q = x then some v else xs.lookup q := by
  induction xs with
  | nil => by_cases h : q = x
           · simp [put,h]
           · simp [put,beq_eq_false_iff_ne.mpr h,h,List.lookup]
  | cons a xs ih =>
    obtain ⟨k,w⟩ := a
    by_cases e : x = k
    · subst k
      by_cases h : q = x
      · simp [put,h]
      · simp [put,List.lookup,beq_eq_false_iff_ne.mpr h,h]
    · by_cases h : q = k
      · subst k
        simp [put,List.lookup,e,Ne.symm e]
      · simp [put,List.lookup,e,beq_eq_false_iff_ne.mpr h,ih]

theorem agrees [DecidableEq K] (xs : List (K × V)) (q : K) :
    let step := fun (rs : List (K × V)) (x : K × V) =>
      put (fun a b => decide (a = b)) x.1 x.2 rs
    (xs.foldl step []).lookup q =
      (Calls.Gather.appendRows (some .pairs) [] xs).lookup q := by
  dsimp only
  rw [Calls.Gather.lookupLast rfl]
  generalize ([] : List (K × V)) = init
  induction xs generalizing init with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨k,w⟩ := a
    rw [List.foldl_cons,ih,Calls.Gather.latest,lookupPut]

end entries

variable {c : Columns}

-- A comparison is required only for keyed targets. Each argument
-- is a key of exactly the destination type, never a value column.
def Compare : {cols : Columns} → Target cols → Type
  | .single k,.set | .pair k _,.map => Element k → Element k → Bool
  | _,_ => Unit

def insert : {cols : Columns} → (dst : Target cols) → Compare dst →
    List (Row cols) → Row cols → List (Row cols)
  | .single _,.constant,_,xs,x => List.append xs [x.copy]
  | .single _,.slice,_,xs,x => List.append xs [x.copy]
  | .single _,.dynamic,_,xs,x => List.append xs [x.copy]
  | .single _,.set,test,xs,x => Table.Native.insert ⟨test,false⟩ x.copy xs
  | .pair ..,.map,test,xs,(k,v) => put test k.copy v.copy xs

def emit (dst : Target c) (test : Compare dst) (xs batch : List (Row c)) :=
  batch.foldl (insert dst test) xs

theorem batches (dst : Target c) (test : Compare dst) (xs a b) :
    emit dst test xs (a ++ b) = emit dst test (emit dst test xs a) b := by
  simp [emit]

theorem sequence (dst : Target c) (test : Compare dst) (xs ys)
    (plain : Calls.Gather.keyed (outputShape dst) = false) :
    emit dst test xs ys = xs ++ ys.map (copied c) := by
  have step (prev : List (Row c)) (r : Row c) :
      insert dst test prev r = prev ++ [copied c r] := by
    cases dst <;> first | rfl | contradiction
  induction ys generalizing xs with
  | nil => simp [emit]
  | cons a ys ih =>
    change emit dst test (insert dst test xs a) ys = _
    rw [ih,step]
    simp

theorem exactSpread {dst : Target c} {src contents batch}
    (ok : Spreads dst src contents batch) (test : Compare dst) (xs)
    (plain : Calls.Gather.keyed (outputShape dst) = false) :
    emit dst test xs batch = xs ++ contents.map (copied c) := by
  have forward : Calls.Gather.keyed (inputShape src) = false := by
    have valid := ok.1
    cases dst <;> cases src <;> first | rfl | contradiction
  rw [sequence _ _ _ _ plain,sequenceOrder ok forward,List.map_map]
  congr 2
  exact funext (copiedTwice c)

theorem repeatedKey {k v : Layout} (test : Element k → Element k → Bool)
    (key old : Element k) (value prior : Element v) (rest : List (Element k × Element v))
    (hit : test key.copy old = true) :
    insert (.map : Target (.pair k v)) test ((old,prior)::rest) (key,value) =
      (old,value.copy)::rest := representative _ _ _ _ _ _ hit

end Production.Standard.General.Gather
