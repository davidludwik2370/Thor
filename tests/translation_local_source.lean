import ThorLocalSource
open ThorInput ThorFrontParse ThorFrontGrammar ThorLocalSource
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace LocalFile

-- No calls to the scanner or parser in the hypotheses. There are file
-- siblings on both sides of the procedure and no ';' before the brace.
def raw := word "package a\nk::1\nf::proc(){ x: int = 3; y :> x }\ng::4"
def pre := [tok "k" 10,tok ":" 11,tok ":" 12,tok "1" 13,tok ";" 14]
def left := [tok "x" 26,tok ":" 27,tok "int" 29,tok "=" 33,tok "3" 35]
def right := [tok "y" 38,tok ":" 40,tok ">" 41,tok "x" 43]
def body := left ++ tok ";" 36 :: (right ++ [tok "}" 45])
def post := [tok "g" 47,tok ":" 48,tok ":" 49,tok "4" 50,tok ";" 51]
def whole := tok "package" 0 :: tok "a" 8 :: tok ";" 9 ::
    (pre ++ (procTokens (tok "f" 15) 16 17 18 22 23 24 body ++ tok ";" 46::post))

theorem bytes : Source raw 0 whole := by
  refine ⟨by decide,⟨Nat.le_refl 0,.done rfl⟩,whole,whole,?_,groupedAll whole,linesAll raw 0 _⟩
  change Lexical raw 0 [] [] .code whole
  unfold raw word
  repeat first
    | apply Lexical.endCode
    | apply Lexical.newline
    | refine Lexical.whitespace (by decide) ?_
    | refine Lexical.wordByte (by simp [ordinary]) (by decide) ?_
    | refine Lexical.symbol (by simp [ordinary]) (by decide) (by decide) ?_

def x : Group := .last (.plain (tok "x" 26) (by decide)) 27
def y : Group := .last (.plain (tok "y" 38) (by decide)) 40
theorem written : SequenceText body 45 := by
  refine .more (ts := left) 36 (.typed (ts := [tok "int" 29]) (xs := [tok "3" 35])
    x 33 "=" (by constructor; decide) rfl (.name (by constructor <;> decide)) (.inl rfl)
    (.one (.scalar ?_))) (.last (ts := right) 45 (.inferred (xs := [tok "x" 43])
      y 41 ">" (by constructor; decide) (.inr rfl) (.one (.scalar ?_))))
  · exact ⟨by constructor <;> decide,by decide,_,
      .lit (k := "integer") (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨by constructor <;> decide,by decide,_,.ref (by decide)⟩

def k := constant (tok "k" 10) [] (build "Literal" (13,14) (op := "integer")) 12
def g := constant (tok "g" 47) [] (build "Literal" (50,51) (op := "integer")) 49
theorem siblings : Earlier pre [k] ∧ Body post [g] := by
  constructor
  · exact Earlier.entry (x := tok "k" 10) (xs := [tok ":" 11,tok ":" 12,tok "1" 13]) 14
      (.decl (xs := []) (y := tok ":" 11) (rhs := [tok "1" 13]) (more := []) 12
        (by unfold regular; decide) (by decide) (.one _ _ (by decide))
        (.scalar (by constructor <;> decide) (.lit (by decide) (by decide) (by decide) (by decide)))) .nil
  · exact Body.decl (x := tok "g" 47) (y := tok ":" 48) (xs := []) (more := [])
      (rhs := [tok "4" 50]) 49 51 (by unfold regular; decide) (by decide) (.one _ _ (by decide))
      (.scalar (by constructor <;> decide) (.lit (by decide) (by decide) (by decide) (by decide))) .empty

example : ∃ items, Locals body items 45 ∧ derive raw = some (exportTree raw
    (fileTree raw 0 (tok "package" 0) (tok "a" 8)
      [k,procedure (tok "f" 15) 17 18 23 24 45 items,g])) :=
  completeFile (kw := tok "package" 0) (pkg := tok "a" 8) (semi := tok ";" 9)
    (i := 16) (l := 22) (s := 46) bytes (by decide) siblings.1 (by unfold regular; decide)
    (by decide) written siblings.2

-- Force the exact trees too, independently of the existence result.
def intTy := nameTree (tok "int" 29)
def three := build "Literal" (35,36) (op := "integer")
def xItem := record x (some intTy) (some (tok "=" 33)) [three] three
def refX := nameTree (tok "x" 43)
def yItem := record y none (some (tok ">" 41)) [refX] refX
theorem one (p) : Declaration p left xItem (some (tok "=" 33)) :=
  .intro (g := x) (by constructor; decide) (.explicit (xs := [tok "3" 35])
    (ts := [tok "int" 29]) 33 "=" (.inl rfl) rfl (typeAtom (by constructor <;> decide))
    (.one (atom (by constructor <;> decide) (by decide) (.lit (by decide) (by decide) (by decide) (by decide)))))
theorem two : Declaration {} right yItem (some (tok ">" 41)) :=
  .intro (g := y) (by constructor; decide) (.inferred (xs := [tok "x" 43]) 41 ">" (.inr rfl)
    (.one (atom (by constructor <;> decide) (by decide) (.ref (by decide)))))

example : derive raw = some (exportTree raw (fileTree raw 0 (tok "package" 0) (tok "a" 8)
    [k,procedure (tok "f" 15) 17 18 23 24 45 [xItem,yItem],g])) :=
  file (kw := tok "package" 0) (pkg := tok "a" 8) (semi := tok ";" 9)
    (i := 16) (l := 22) (s := 46) (ts := body) bytes (by decide)
    siblings.1 (by unfold regular; decide) (by decide)
    (.more (ts := left) 36 (one _) (.last (ts := right) 45 two)) siblings.2

example (n flag tail) :
    statement (n+1) flag (left ++ tok ";" 36::tail) = some (xItem,tok ";" 36::tail) :=
  nested (one _) (.semi 36) tail flag
example : simple false right = some (yItem,[]) := (headerStmtRead (header two)).1
example (tail) : Rows 1 true (left ++ [tok ";" 36,tok "}" 37] ++ tail) [xItem] 37 tail :=
  rows (.trailing 36 37 (one _)) true tail

end LocalFile

namespace Utf8

def alpha : Token := ⟨[206,177],36⟩
def raw := "#+build darwin\npackage a\nf::proc(){ α~, _, c~ :> pair()\nz: []int }\n".toUTF8.data.toList.map UInt8.toNat
def before := [tok "package" 15,tok "a" 23,tok ";" 24,tok "f" 25,tok ":" 26,tok ":" 27,
  tok "proc" 28,tok "(" 32,tok ")" 33,tok "{" 34]
def ns : Group := .more (.marked alpha 38 (by decide)) 39
  (.more (.plain (tok "_" 41) (by decide)) 42 (.last (.marked (tok "c" 44) 45 (by decide)) 47))
def rhs := [tok ">" 48,tok "pair" 50,tok "(" 54,tok ")" 55]
def after := [tok "z" 57,tok ":" 58,tok "[" 60,tok "]" 61,tok "int" 62,tok "}" 66,tok ";" 67]
def allTokens := before ++ ((ns.tokens ++ rhs) ++ tok ";" 56::after)
theorem bytes : Source raw 15 allTokens := by
  refine ⟨by decide +kernel,?_,allTokens,allTokens,scanExact.mp (by decide +kernel),groupedAll _,linesAll _ _ _⟩
  refine ⟨by decide,?_⟩
  exact Preamble.tag (rest := raw.drop 15) (n := 0) (word "build darwin") (by decide) (.done rfl)

def call := invoked (nameTree (tok "pair" 50)) [] 55
def item := record ns none (some (tok ">" 48)) [call] call
theorem spec : Clause {} ns rhs none (some (tok ">" 48)) [call] call :=
  .inferred (xs := [tok "pair" 50,tok "(" 54,tok ")" 55]) 48 ">" (.inr rfl)
    (.one (noArgs 54 55 (by constructor <;> decide) (by decide) (.ref (by decide))))
theorem known : Declaration {} (ns.tokens ++ rhs) item (some (tok ">" 48)) :=
  .intro (by constructor; decide) spec

example (n flag) : atSource raw 10 (n+1) flag = some (item,tok ";" 56::after) :=
  localRead (before := before) bytes known (.semi 56) n flag
example : Anchored raw item.tree ∧ Located raw alpha ∧ Located raw (tok "~" 45) ∧
    Located raw (tok ">" 48) ∧ Anchored raw call := by
  obtain ⟨_,a,id,edit,sep,_,vals⟩ := fromBytes (before := before) (tail := after) bytes
    (by constructor; decide) spec (.semi 56) 0 false
  exact ⟨a,id alpha (by simp [ns,Group.first,Name.id]),edit 45 (by decide),sep _ rfl,
    vals call (List.mem_cons_self ..)⟩

def details (it : Item) := let .node _ _ _ info := it.tree; info
example : item.tree.span = (36,56) := rfl
example : (details item).edits = [(38,39,""),(45,46,""),(48,49,"=")] := rfl
example : (details item).separators = [(36,48,49)] := rfl
example : (details item).edits ≠ [(36,37,""),(45,46,""),(48,49,"=")] := by decide +kernel
example : item.tree.span ≠ (36,57) := by decide +kernel
example : ¬ Located raw (tok "~" 37) := by unfold Located; decide +kernel

-- Any competing declaration that starts here must preserve the same
-- item and the whole next declaration, even with an implicit terminator.
example {ts it sep rest} (b : Declaration {} ts it sep)
    (eq : (ns.tokens ++ rhs) ++ tok ";" 56::after = ts ++ tok "}" 66::rest) : False := by
  have bad := (ThorLocalSource.unique known b (.semi 56) (.close 66) eq).2.2.1
  cases bad
end Utf8

namespace Weighted
def raw := word "x, y := 0, f\"{((((x))))}\""
def rich := tok "f\"{((((x))))}\"" 11
def field := [tok "(" 14,tok "(" 15,tok "(" 16,tok "(" 17,tok "x" 18,
  tok ")" 19,tok ")" 20,tok ")" 21,tok ")" 22]
def ns : Group := .more (.plain (tok "x" 0) (by decide)) 1 (.last (.plain (tok "y" 3) (by decide)) 5)
def ts := ns.tokens ++ [tok "=" 6,tok "0" 8,tok "," 9,rich]
theorem tokens : Source raw 0 (ts ++ [tok ";" 25]) :=
  ⟨by decide,⟨Nat.le_refl 0,.done rfl⟩,ts ++ [tok ";" 25],ts ++ [tok ";" 25],scanExact.mp (by decide +kernel),
    groupedAll _,linesAll _ _ _⟩

-- Five expression levels inside one token already exceed the old
-- allowance even with the final semicolon included.
def finalInput := [rich,tok ";" 25]
example : finalInput.length + 1 < 6 ∧ 6 ≤ cost [rich] := by decide +kernel
example : (exprUsing {} (finalInput.length + 1) {} 1 finalInput).isNone = true ∧
    (exprUsing {} 5 {} 1 finalInput).isNone = true ∧
    (exprUsing {} 6 {} 1 finalInput).isSome = true ∧
    (expression finalInput).isSome = true := by decide +kernel
theorem depth : ValueText 1 field :=
  .paren (ts := field.drop 1 |>.take 7) 14 22
   (.paren (ts := field.drop 2 |>.take 5) 15 21
    (.paren (ts := field.drop 3 |>.take 3) 16 20
      (.paren (ts := [tok "x" 18]) 17 19
        (.scalar ⟨by constructor <;> decide,by decide,_,.ref (by decide)⟩))))

example : ∃ it, atSource raw 0 1 false = some (it,[tok ";" 25]) ∧
    it.tree.span = (0,25) := by
  obtain ⟨props,trace⟩ := (interpolationExact (t := rich) (spans := [(14,23)])).mp (by decide +kernel)
  obtain ⟨x,proof⟩ := valueDepth depth {}
  have inside : Fields {} rich [(14,23)] [x] := by
    refine .next (ts := field) (rest := [tok ";" 23]) (scanned := field ++ [tok ";" 23])
      (ops := field ++ [tok ";" 23]) (by decide) (by decide) (by decide)
      (scanExact.mp (by decide +kernel)) (groupedAll _) (linesAll _ _ _) ?_ proof (.inr rfl) .nil
    unfold field
    repeat refine .step (by decide) (by decide) ?_
    exact .nil (by decide)
  have value := ThorLocalSource.interpolation (lo := 1) trace inside (by decide +kernel)
  have zero : Scalar (tok "0" 8) (build "Literal" (8,9) (op := "integer")) :=
    .lit (by decide) (by decide) (by decide) (by decide)
  have args := Initializers.more 9 (atom (lo := 1) (by constructor <;> decide)
    (by decide) zero) (.one value)
  have d := Declaration.intro (g := ns) (by constructor; decide) (.inferred 6 "=" (.inl rfl) args)
  exact ⟨_,localRead (before := []) (tail := []) tokens d (.semi 25) 0 false,rfl⟩
end Weighted

namespace Shapes

def i : Group := .last (.plain (tok "i" 2) (by decide)) 3
def ty := [tok "map" 5,tok "[" 8,tok "int" 9,tok "]" 12,tok "[" 13,tok "]" 14,
  tok "^" 15,tok "lib" 16,tok "." 19,tok "T" 20]
theorem compound : Written (i.tokens ++ ty) :=
  .bare i (by constructor; decide) rfl
    (.map (ks := [tok "int" 9]) 5 8 12 (.name (by constructor <;> decide))
      (.slice 13 14 (.ptr 15 (.field 19 (by constructor <;> decide) (by decide)))))

example (tail) : ∃ it, statement 1 false ((i.tokens ++ ty) ++ tok "}" 21::tail) =
    some (it,tok "}" 21::tail) ∧ it.tree.span = (2,21) := by
  obtain ⟨it,_,d⟩ := construct compound {}
  obtain ⟨⟨a,h,_,s⟩,b,k,_,u⟩ := aligned d
  change some (tok "i" 2) = some a at h
  change some (tok "T" 20) = some b at k
  obtain rfl := Option.some.inj h
  obtain rfl := Option.some.inj k
  exact ⟨it,ThorLocalSource.read d (.close 21) tail 0 false,Prod.ext s.symm u.symm⟩

example : TypeText [tok "[" 0,tok "2" 1,tok "]" 2,tok "[" 3,tok "dynamic" 4,tok "]" 11,tok "int" 12] :=
  .fixed 0 2 ⟨by constructor <;> decide,by decide,_,
    .lit (k := "integer") (by decide) (by decide) (by decide) (by decide)⟩
    (by decide) (.dynamic 3 4 11 (.name (by constructor <;> decide)))

def idx := [tok "x" 7,tok "[" 8,tok "n" 9,tok "]" 10]
def nestedCall := [tok "f" 5,tok "(" 6] ++ idx ++ [tok ")" 11]
example : ValueText 1 nestedCall :=
  .arg (t := tok "x" 7) (ts := idx.drop 1) 6 11
    ⟨by constructor <;> decide,by decide,_,.ref (by decide)⟩ (by decide) (by decide)
    (.index (t := tok "n" 9) (ts := []) 8 10
      ⟨by constructor <;> decide,by decide,_,.ref (by decide)⟩ (by decide)
      (.scalar ⟨by constructor <;> decide,by decide,_,.ref (by decide)⟩))

def add := [tok "x" 5,tok "+" 6,tok "-" 7,tok "n" 8]
example : Written (i.tokens ++ tok ">" 4::(add ++ [tok "," 9,tok "f" 11,tok "(" 12,tok ")" 13])) :=
  .inferred i 4 ">" (by constructor; decide) (.inr rfl)
    (.more (ts := add) 9
      (.infixOp ⟨by constructor <;> decide,by decide,_,.ref (by decide)⟩
        (by constructor <;> decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (.negate 7 (by decide) (.scalar ⟨by constructor <;> decide,by decide,_,.ref (by decide)⟩)))
      (.one (.call 12 13 ⟨by constructor <;> decide,by decide,_,.ref (by decide)⟩)))

-- Missing type, missing values, marked typed locals and illegal delimiters
-- cannot become declarations by consuming the next statement.
def malformed (s : String) := (derive (word ("package a\nf::proc(){ " ++ s ++ "; y := 7 }"))).isNone
example : ["x:", "x: int =", "x :>", "x := 3,", "x: int > 2,", "x~: int",
    "x~, y: int = 1,2", "_~ := a", "x :> a[1", "x: [] = 2", "x := 3 y := 4"].all malformed = true :=
  by decide +kernel
-- Derive both child budgets for any number of nested tokens. The
-- procedure reading this statement still needs just one statement level.
def pointers : Nat → Nat → Tokens
  | pos, 0 => [tok "int" pos]
  | pos, n+1 => tok "^" pos :: pointers (pos+1) n

def grouped : Nat → Nat → Tokens
  | pos, 0 => [tok "x" pos]
  | pos, n+1 => tok "(" pos :: (grouped (pos+1) n ++ [tok ")" (pos+2*n+2)])

theorem ptrSyntax (pos m : Nat) : TypeText (pointers pos m) := by
  induction m generalizing pos with
  | zero =>
    refine .name ?_
    constructor <;> simp only [isName,txt,tok] <;> decide
  | succ m ih => exact .ptr _ (ih _)

theorem groupedSyntax (pos n : Nat) : ValueText 1 (grouped pos n) := by
  induction n generalizing pos with
  | zero =>
    refine .scalar ⟨?_,?_,_,.ref ?_⟩
    · constructor <;> first | rfl | simp only [txt,tok] <;> decide
    · simp only [txt,tok]; decide
    · simp only [isName,txt,tok]; decide
  | succ n ih => exact .paren _ _ (ih _)

example (m n : Nat) (tail : Tokens) :
    let rest := tok ";" (12+m+2*n)::tail
    ∃ it, statement 1 true ((i.tokens ++ (pointers 5 m ++ tok "=" (9+m)::grouped (11+m) n)) ++ rest)
      = some (it,rest) := by
  obtain ⟨it,_,h⟩ := construct (.typed i (9+m) "=" (by constructor; decide) rfl
    (ptrSyntax 5 m) (.inl rfl) (.one (groupedSyntax (11+m) n))) {}
  exact ⟨it,ThorLocalSource.read h (.semi (12+m+2*n)) tail 0 true⟩
end Shapes
