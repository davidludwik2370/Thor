import ThorFrontGrammar
open ThorFrontGrammar ThorFrontParse ThorInput
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

-- The original audit witness now has a positive derivation. Vary both
-- the enclosing procedure mode and the tokens after the delimiter.
def typedLocal := [tok "x" 0,tok ":" 1,tok "int" 3,tok "=" 7,tok "3" 9,tok ";" 10]
def three := build "Literal" (9,10) (op := "integer")
def intType := nameTree (tok "int" 3)
def typedItem (op : String) :=
  variableItem (tok "x" 0) [] (some intType) (some (tok op 7)) [three] three

theorem initializerThree (p : Extensions) (tail : Tokens) :
    ExprValues p (tok "3" 9::tok ";" 10::tail) [three] (tok ";" 10::tail) :=
  .last (d := 1) (Nat.succ_pos _) ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide)
    (.lit (by decide) (by decide) (by decide) (by decide)),
    .stop (by constructor <;> decide),.stop (by decide)⟩ rfl

theorem explicitLocal (n : Nat) (flag : Bool) (tail : Tokens) (op : String)
    (ok : op = "=" ∨ op = ">") :
    Commands (n+1) flag (tok "x" 0::tok ":" 1::tok "int" 3::tok op 7::tok "3" 9::tok ";" 10::tail)
      (typedItem op) (tok ";" 10::tail) := by
  refine Command.localBinding <| LocalBinding.mk (xs := []) (y := tok ":" 1)
    (rhs := tok "int" 3::tok op 7::tok "3" 9::tok ";" 10::tail)
    (by constructor; decide) (.one _ 1 (by decide))
    (.typed 7 op ok rfl rfl rfl ?_ (Nat.succ_pos _) (initializerThree _ tail) (by simp) rfl)
  rcases ok with rfl|rfl <;> exact .name (by constructor <;> decide) (by decide) (by decide)

example : ThorFrontLex.scan (word "x: int = 3;") 0 = some typedLocal := by decide +kernel
example (n : Nat) (flag : Bool) (tail : Tokens) :
    statement (n+1) flag (typedLocal ++ tail) = some (typedItem "=",tok ";" 10::tail) :=
  commandRead (explicitLocal n flag tail "=" (.inl rfl))

-- Exercise both operators with groups, as well as an explicit type with
-- no initializer. A group may use a single multi-result expression.
example (flag : Bool) (op : String) (ok : op = "=" ∨ op = ">") :
    Commands 1 flag [tok "a" 0,tok "," 1,tok "b" 3,tok ":" 5,tok op 6,tok "3" 9,tok ";" 10]
      (variableItem (tok "a" 0) [tok "b" 3] none (some (tok op 6)) [three] three) [tok ";" 10] :=
  Command.localBinding <| LocalBinding.mk (y := tok "," 1) (xs := [tok "b" 3,tok ":" 5])
    (rhs := [tok op 6,tok "3" 9,tok ";" 10])
    (by constructor; decide) (.many _ 1 (by decide) (.one _ 5 (by decide)))
    (.inferred 6 op ok (initializerThree _ []) (by decide) rfl)

example (flag : Bool) :
    Commands 1 flag [tok "x" 0,tok ":" 1,tok "int" 3,tok "}" 6]
      (variableItem (tok "x" 0) [] (some intType) none [] intType) [tok "}" 6] :=
  Command.localBinding <| LocalBinding.mk (y := tok ":" 1) (xs := []) (rhs := [tok "int" 3,tok "}" 6])
    (by constructor; decide) (.one _ 1 (by decide))
    (.bare rfl rfl rfl (.name (by constructor <;> decide) (by decide) (by decide)) (by decide) rfl)

-- Both separator edits matter, including their order and byte offsets.
def edits (v : Item) := let .node _ _ _ info := v.tree; info.edits
example : edits (typedItem "=") = [] := rfl
example : edits (typedItem ">") = [(7,8,"=")] := rfl
def scopedResult (op : String) :=
  scopedItem [2] (variableItem (tok "x" 0) [] none (some (tok op 4)) [three] three)
example : edits (scopedResult "=") = [(2,3,"")] := rfl
example : edits (scopedResult ">") = [(2,3,""),(4,5,"=")] := rfl

example (flag : Bool) (op : String) (ok : op = "=" ∨ op = ">") :
    Commands 1 flag [tok "x" 0,tok "~" 2,tok ":" 3,tok op 4,tok "3" 9,tok ";" 10]
      (scopedResult op) [tok ";" 10] :=
  Command.localBinding <| LocalBinding.mk (y := tok "~" 2) (xs := [tok ":" 3])
    (rhs := [tok op 4,tok "3" 9,tok ";" 10]) (by constructor; decide)
    (.owner _ 2 3 (by decide)) (.inferred 4 op ok (initializerThree _ []) (by decide) rfl)

-- The same variable derivation can be installed at either scope when
-- both readers use the same expression depth and no binder requests cleanup.
example {x y xs more rhs d rest} (flag : Bool) (n : Nat)
    (a : regular x) (o : Ordinary x) (g : Names (x::y::xs) (x::more) [])
    (v : Variable (embedded (Commands (((x::y::xs) ++ rhs).length+1))) x more [] rhs d rest) :
    topLevel (n+1) ((x::y::xs) ++ rhs) = some (d,rest) ∧
    statement (((x::y::xs) ++ rhs).length+2) flag ((x::y::xs) ++ rhs) = some (d,rest) :=
  ⟨variableRead n a o g v, commandRead (Command.localBinding (.mk o g v))⟩

-- A mark cannot leak into a file, a typed binding, a discard or a constant.
example (n : Nat) (op : String) (tail : Tokens) :
    topLevel (n+1) (tok "x" 0::tok "~" 2::tok ":" 3::tok op 4::tail) = none := by
  rw [topLevel.eq_1]
  rfl

example : nameGroup [tok "_" 0,tok "~" 1,tok ":" 2] = none := by decide +kernel
example : nameGroup [tok "x" 0,tok "," 1,tok ":" 2] = none := by decide +kernel
example (p : Extensions) (t : Tokens) (it : Item) (rest : Tokens) (i : Nat) (scopes : List Nat) :
    ¬ Variable p (tok "x" 0) [] scopes (tok ":" i::t) it rest := by
  intro h
  generalize eq : tok ":" i::t = input at h
  cases h with
  | inferred j op kind => rcases kind with rfl|rfl <;> cases eq
  | typed _ _ _ miss | bare miss => subst input; exact Bool.noConfusion miss

example (p : Extensions) (t : Tokens) (it : Item) (rest : Tokens) (i : Nat) :
    ¬ Variable p (tok "x" 0) [] [i] (tok "int" 4::t) it rest := by
  intro h
  generalize eq : tok "int" 4::t = input at h
  cases h with
  | inferred j op kind => rcases kind with rfl|rfl <;> cases eq

-- Partial and multiple ownership use the same name list. The next
-- initializer remains after the separator even when the group is long.
def owners := [tok "a" 0,tok "~" 1,tok "," 2,tok "_" 3,tok "," 4,tok "b" 5,tok "~" 6,tok ":" 7]
def ownerNames := [tok "a" 0,tok "_" 3,tok "b" 5]
theorem groupedOwners : Names owners ownerNames [1,6] :=
  .owners _ 1 2 (by decide) (.many _ 4 (by decide) (.owner _ 6 7 (by decide)))
example (tail : Tokens) : nameGroup (owners ++ tail) = some (ownerNames,[1,6],tail) :=
  group groupedOwners tail
example (n : Nat) (tail : Tokens) : topLevel (n+1) (owners ++ tail) = none := by
  unfold owners
  rw [List.cons_append,List.cons_append,topLevel.eq_1]
  rfl

example (op : String) (ok : op = "=" ∨ op = ">") :
    HeaderStmt [tok "x" 0,tok ":" 1,tok "int" 3,tok op 7,tok "3" 9] (typedItem op) := by
  refine .bind (.mk (xs := []) (y := tok ":" 1) (rhs := [tok "int" 3,tok op 7,tok "3" 9])
    (by constructor; decide) (.one _ 1 (by decide))
    (.typed (d := 1) (rhs := [tok "3" 9]) 7 op ok rfl rfl rfl ?_ (Nat.succ_pos _)
      (.last (d := 1) (by decide) ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide)
        (.lit (by decide) (by decide) (by decide) (by decide)),.done,.done⟩ rfl) (by decide) rfl))
  rcases ok with rfl|rfl <;> exact .name (by constructor <;> decide) (by decide) (by decide)

-- The reader cannot synthesize a missing initializer from an explicit
-- type, consume a comma without a following value, or type a scoped name.
example : (simple false [tok "x" 0,tok ":" 1,tok "int" 3,tok "=" 7,tok ";" 8]).isNone :=
  by decide +kernel
example : (simple false [tok "x" 0,tok ":" 1,tok ">" 2,tok "3" 4,tok "," 5,tok ";" 6]).isNone :=
  by decide +kernel
example : (simple false [tok "x" 0,tok "~" 1,tok ":" 2,tok "int" 4,tok "=" 8,tok "3" 10]).isNone :=
  by decide +kernel

-- A grouped declaration keeps the association of each mark with its
-- own binder, even across trivia. Reject the first-name-for-all mutation.
def ownerSource := word "package m\nf :: proc() { a~, b /*gap*/ ~ :> pair() }\n"
def ownerPacket := (derive ownerSource).get (by decide +kernel)
def ownerDetails : ThorFrontGrammar.Details :=
  ⟨[(30,37)],[],[(24,49)],[(24,25,26),(28,38,39)],[],[],[]⟩
example : PositionEvidence ownerSource ownerPacket ownerDetails :=
  positionsExact.mp (by decide +kernel)
example : ¬ PositionEvidence ownerSource ownerPacket
    {ownerDetails with scopeMarks := [(24,25,26),(24,38,39)]} := by
  rw [←positionsExact]
  decide +kernel
