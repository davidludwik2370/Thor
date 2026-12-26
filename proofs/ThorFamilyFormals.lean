import ThorFrontBodies
import ThorFrontGrammar

/- The catalog's header reader is separate from the syntax reader. Establish
   its result even with an arbitrary continuation after the opening brace. -/
namespace ThorFamilyFormals
open ThorInput (Token Tokens identifier)
open ThorFrontRead (str tok nextTo)
open ThorFrontCatalog
open ThorFrontInfer ThorFrontArguments
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev tk := ThorFrontGrammar.tok
def group (x : Token) : Group := ⟨[(x.pos,⟨str x,.atom "int" false,.required⟩)],none,none,none,none⟩
def arg (x : Token) (p : Nat) (ts : Tokens) :=
  x :: tk ":" p :: tk "int" (p+2) :: tk ")" (p+5) :: ts

theorem input {x : Token} (h : identifier x.text) (c d p ts) :
    parameter c d [] [] (arg x p ts) = some (group x,tk ")" (p+5)::ts) := by
  have pair : together (arg x p ts) =
      some ([x],tk "int" (p+2)::tk ")" (p+5)::ts) := by
    rw [arg,together,togetherWith]
    simp only [h,Bool.true_or]
    rfl
  rw [parameter,pair]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rfl

theorem params {x : Token} (h : identifier x.text)
    (close : tok x ")" = false) (dollar : tok x "$" = false) (c d n p ts) :
    formals c d [] (n+1) [] (arg x p ts) = some ([group x],none,ts) := by
  unfold arg
  rw [formals]
  have i := input h c d p ts
  unfold arg at i
  simp only [close,dollar,Bool.false_eq_true,Bool.false_and,ite_false,
    List.filterMap_nil,i,Option.bind_eq_bind,Option.bind_some]
  rfl

def result (p : Nat) (ts : Tokens) :=
  tk "-" (p+7) :: tk ">" (p+8) :: tk "int" (p+10) :: tk "{" (p+14) :: ts

theorem out (c d p ts) :
    outputs c d [] (result p ts) = some ([⟨none,.atom "int" false⟩],tk "{" (p+14)::ts) := by
  unfold outputs result
  have h : nextTo (tk "-" (p+7)) (tk ">" (p+8)) = true := beq_self_eq_true _
  simp only [h]
  rfl
theorem read {x : Token} (h : identifier x.text)
    (close : tok x ")" = false) (start : tok x "(" = false) (dollar : tok x "$" = false)
    (c) {d : Raw} (q p : Nat) (ts : Tokens)
    (hd : d.payload = tk "fn" (q+3)::tk "(" (q+5)::arg x p (result p ts))
    (endOk : ts.getLast?.any (tok · "}") = true) :
    procedure c d = some ⟨d,(d.site.1,q+3),(group x).fields,[],[],[],[],none,
      [⟨none,.atom "int" false⟩],[],none,ts⟩ := by
  have hp : paramTokens 0 (arg x p (result p ts)) = [x,tk ":" p,tk "int" (p+2)] := by
    rw [arg,paramTokens]
    simp only [close,start,Bool.false_and,Bool.false_eq_true,ite_false]
    rfl
  have hn : (([x,tk ":" p,tk "int" (p+2)].zip [tk ":" p,tk "int" (p+2)]).filterMap
      fun (a,b) => if tok a "$" then some (str b) else none) = [] := by
    simp only [List.zip_cons_cons,List.filterMap_cons,dollar,Bool.false_eq_true,ite_false]
    rfl
  rw [procedure,hd]
  simp only [hp,List.tail_cons,hn,List.filter_nil,List.any_nil]
  have i : formals c d [] (arg x p (result p ts)).length [] (arg x p (result p ts)) =
      some ([group x],none,result p ts) := params h close dollar c d _ _ _
  simp only [i,out,Option.bind_eq_bind,Option.bind_some,endOk]
  rfl

end ThorFamilyFormals
