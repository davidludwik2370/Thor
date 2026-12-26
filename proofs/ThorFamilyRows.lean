import ThorFamilySyntax
import ThorFamilyPlan

/- The preorder wire format is positional. Specify each row directly,
   including source spans, operator, parent and edges, without running
   emit, resolving roles or looking up a name in the output. -/
namespace ThorFamilyRows
open ThorIndexFrontend (Row Wire)
open ThorFamilyWords (token)
open ThorFamilyLex (next symbolAt pivot)
open ThorFamilyBody (items close)
open ThorFamilyParse (raw)
open ThorFamilySyntax (root packet)
open ThorFrontParse
open ThorFrontGrammar (tok)
open ThorScalar (Bytes Step File well admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def ident (t : ThorInput.Token) (parent : Nat) : Row :=
  ⟨"Ident",extent t,some parent,txt t,"",0,⟨[],[]⟩⟩

def binding (p : Nat) (x : Bytes) (a : Step) (i parent : Nat) : Wire :=
  let name := token a.localName (p+4)
  let j := p+4+a.localName.length+4
  let op := j+a.literal.length+1
  let lit := extent (token a.literal j)
  let arg := token x (op+2)
  let rhs := (j,finish arg)
  [⟨"Declaration",(p+4,finish arg),some parent,"","",0,
      ⟨[],[("attributes",[]),("names",[extent name]),("values",[rhs])]⟩⟩,
   ident name i,
   ⟨"Binary",rhs,some i,"",txt ⟨[a.op.toNat],op⟩,0,
      ⟨[("left",lit),("right",extent arg)],[]⟩⟩,
   ⟨"Literal",lit,some (i+2),"","integer",0,⟨[],[]⟩⟩,
   ident arg (i+2)]

def body : Nat → Bytes → List Step → Nat → Nat → Wire
  | p,x,[],i,parent =>
    let v := token x (p+4)
    [⟨"Return",extent v,some parent,"","",0,⟨[],[("values",[extent v])]⟩⟩,ident v i]
  | p,x,a::as,i,parent =>
    binding p x a i parent ++ body (next p x a) a.localName as (i+5) parent

theorem one (p x) {a : Step} (sym : ThorScalar.supported a.op) (i parent) :
    emit (ThorFamilyBody.line p x a).tree i (some parent) = binding p x a i parent := by
  cases a with
  | mk name literal op =>
    simp [ThorScalar.supported] at sym
    rcases sym with (rfl|rfl)|rfl <;> rfl

theorem preorder {xs used} (ok : well used xs) (p x i parent) :
    forest ((items p x xs).map Item.tree) i parent = body p x xs i parent := by
  induction xs generalizing used p x i with
  | nil => rfl
  | cons a as ih =>
    simp only [well,Bool.and_eq_true_iff] at ok
    simp only [items,List.map_cons,forest,one p x ok.1.2,body,ih ok.2]
    rfl

theorem count (p x xs i parent) :
    (body p x xs i parent).length = xs.length*5+2 := by
  induction xs generalizing p x i with
  | nil => rfl
  | cons a as ih =>
    simp only [body,List.length_append,ih,List.length_cons,show (binding p x a i parent).length = 5 from rfl]
    omega

def header (lib : Bool) (f : File) : Wire :=
  let z := symbolAt lib f
  let endPos := close (pivot lib f) f.param f.steps+1
  let sym := token f.symbol z
  let k := z+f.symbol.length+4
  let x := token f.param (k+3)
  let r := k+3+f.param.length
  let t := tok "int" (r+2)
  let u := tok "int" (r+10)
  let owner := if lib then 5 else 3
  let q := 8+f.pkg.length
  let attr := tok "export" (q+3)
  let marker := (q+1,q+10)
  let sig := (k,r+13)
  let block := (r+14,endPos)
  let args := (k+3,r+5)
  let param := (k+3,finish t)
  let result := extent u
  [⟨"File",(0,(raw lib f).length),none,txt (token f.pkg 8),"",0,
      ⟨[("package",extent (token f.pkg 8))],[]⟩⟩,
   ⟨"Declaration",(if lib then q+1 else z,endPos),some 0,"","",0,
      ⟨[],[("attributes",if lib then [marker] else []),("names",[extent sym]),("values",[(k,endPos)])]⟩⟩] ++
  (if lib then [⟨"Attribute",marker,some 1,"","",0,⟨[],[("elems",[extent attr])]⟩⟩,ident attr 2] else []) ++
  [ident sym 1,
   ⟨"Procedure",(k,endPos),some 1,"","",0,⟨[("body",block),("type",sig)],[("where",[])]⟩⟩,
   ⟨"ProcedureType",sig,some owner,"","",0,⟨[("params",args),("results",result)],[]⟩⟩,
   ⟨"Fields",args,some (owner+1),"","",0,⟨[],[]⟩⟩,
   ⟨"Field",param,some (owner+2),"","",0,⟨[("type",extent t)],[("names",[extent x])]⟩⟩,
   ident x (owner+3),ident t (owner+3),
   ⟨"Fields",result,some (owner+1),"","",0,⟨[],[]⟩⟩,
   ⟨"Field",result,some (owner+6),"","",0,⟨[("type",result)],[("names",[])]⟩⟩,
   ident u (owner+7),
   ⟨"Block",block,some owner,"","",0,⟨[],[]⟩⟩]

def entry (b i : Nat) : Wire :=
  let t := tok "main" (b+2)
  [⟨"Declaration",(b+2,b+19),some 0,"","",0,
     ⟨[],[("attributes",[]),("names",[extent t]),("values",[(b+10,b+19)])]⟩⟩,
   ident t i,
   ⟨"Procedure",(b+10,b+19),some i,"","",0,
     ⟨[("body",(b+17,b+19)),("type",(b+10,b+16))],[("where",[])]⟩⟩,
   ⟨"ProcedureType",(b+10,b+16),some (i+2),"","",0,⟨[("params",(b+15,b+15))],[]⟩⟩,
   ⟨"Fields",(b+15,b+15),some (i+3),"","",0,⟨[],[]⟩⟩,
   ⟨"Block",(b+17,b+19),some (i+2),"","",0,⟨[],[]⟩⟩]

theorem mainRows (b i) :
    forest [(ThorFamilyParse.mainItem b).tree] i 0 = entry b i := by rfl

def statements (lib : Bool) (f : File) :=
  let start := (ThorFamilyPlan.derived lib f).owner
  forest ((items (pivot lib f) f.param f.steps).map Item.tree) (start+10) (start+9)

theorem library (f : File) : (packet true f).input.raw =
    header true f ++ (((statements true f ++ []) ++ []) ++ []) := by rfl

theorem application (f : File) :
    let b := close (pivot false f) f.param f.steps
    let decl := (ThorFamilyParse.fnItem (symbolAt false f) (pivot false f) f).tree
    (packet false f).input.raw = header false f ++
      (((statements false f ++ []) ++ []) ++ forest [(ThorFamilyParse.mainItem b).tree]
        (1+(emit decl 1 (some 0)).length) 0) := by rfl


theorem firstSize (f : File) :
    let decl := (ThorFamilyParse.fnItem (symbolAt false f) (pivot false f) f).tree
    (emit decl 1 (some 0)).length = 12 + (statements false f).length := by
  have h : emit (ThorFamilyParse.fnItem (symbolAt false f) (pivot false f) f).tree 1 (some 0) =
      (header false f).tail ++ ((statements false f ++ []) ++ []) := by rfl
  simp only [h,List.append_nil,List.length_append]
  rfl

def rows (lib : Bool) (f : File) :=
  let start := (ThorFamilyPlan.derived lib f).owner
  let p := pivot lib f
  header lib f ++ body p f.param f.steps (start+10) (start+9) ++
    if lib then [] else entry (close p f.param f.steps) (15 + f.steps.length*5)

theorem layout {lib f} (ok : admissible lib f) : (packet lib f).input.raw = rows lib f := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  cases lib
  · rw [application]
    simp only [firstSize f,mainRows,statements,preorder ok.2,count,rows,
      List.append_nil,List.append_assoc,Bool.false_eq_true,ite_false]
    rw [show 1+(12+(f.steps.length*5+2)) = 15+f.steps.length*5 by omega]
  · rw [library]
    simp only [statements,preorder ok.2,rows,List.append_nil,ite_true]

theorem size (lib f) : (rows lib f).length = (if lib then 17 else 21) + f.steps.length * 5 := by
  have len : (header lib f).length = if lib then 15 else 13 := by cases lib <;> rfl
  have six (b i) : (entry b i).length = 6 := rfl
  cases lib <;> simp only [rows,List.length_append,len,count,ite_true,
    Bool.false_eq_true,ite_false,six,List.length_nil] <;> omega

theorem received {lib f} (ok : admissible lib f) :
    (derive (raw lib f)).map (·.input.raw) = some (rows lib f) := by
  simp [ThorFamilySyntax.parsed ok,layout ok]

end ThorFamilyRows
