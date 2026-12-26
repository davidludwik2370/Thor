import ThorFamilyArithmetic

namespace ThorFamilyLocalTrace
open ThorFamilyOperands
open ThorFamilyArithmetic
open ThorFamilyFormals (tk)
open ThorFamilyWords (token ordinary)
open ThorFamilyWorld (world body)
open ThorInput (Tokens identifier)
open ThorFrontRead (tok)
open ThorFrontExpr ThorFrontBodies
open ThorScalar (File Bytes Step name)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def context (lib : Bool) (f : File) : Context :=
  ⟨world lib f,body lib f,⟨(body lib f).start,[]⟩⟩

def Vacant (e : Env) (used : List Bytes) :=
  ∀ y, name y → y ∉ used → e.scope.localNames.lookup (label y) = none

def add (e : Env) (y : Bytes) (p : Nat) : Env :=
  ⟨⟨e.scope.outer,(label y,.atom "int" false)::e.scope.localNames⟩,
    (label y,p)::e.sites,e.handlers,e.frozen⟩

def freeze (e : Env) (y : Bytes) (p : Nat) := {add e y p with frozen := p::e.frozen}

theorem push {e used y} (fresh : Vacant e used) (hy : name y) (p : Nat) :
    Vacant (freeze e y p) (y::used) := by
  intro z hz notin
  simp only [List.mem_cons,not_or] at notin
  have ne : label z ≠ label y := fun eq => notin.1 (inject hz hy eq)
  simp [freeze,add,List.lookup_cons,beq_eq_false_iff_ne.mpr ne,fresh z hz notin.2]

theorem assigned {e x site used y} (valid : Points e x site) (fresh : Vacant e used)
    (hy : name y) (absent : y ∉ used) (p : Nat) :
    bindLocal e (token y p) (.atom "int" false) = some (add e y p) ∧
    Points (freeze e y p) y p := by
  have bound : bindLocal e (token y p) (.atom "int" false) = some (add e y p) := by
    have eq : ThorFrontRead.str (token y p) = label y := rfl
    simp only [bindLocal,ThorFrontScope.declare,eq,fresh y hy absent]
    rfl
  have pair := ThorFrontExpr.fresh bound
  exact ⟨bound,pair.1,pair.2,valid.2.2⟩

theorem plain {y} (hy : name y) (sub ctx e p ts) :
    oneAt sub ctx {} e (token y p) ts = statement ctx false e (token y p) ts := by
  have no {k} (test : ordinary (ThorScalar.ascii k) = false) : tok (token y p) k = false :=
    ThorFamilyCatalog.different hy p test
  simp only [oneAt,no (k:="break") (by decide),no (k:="continue") (by decide),
    no (k:="{") (by decide),no (k:="defer") (by decide),no (k:="when") (by decide),
    no (k:="if") (by decide),no (k:="for") (by decide),no (k:="switch") (by decide),
    Bool.false_or,Bool.false_eq_true,ite_false]
  rfl

theorem last {x e site} (hx : name x) (valid : Points e x site) (lib f p s) :
    statement (context lib f) false e (token x p) [tk ";" s,tk "}" (s+1)] =
      some ({refs := [(p,(0,site))]},e,[tk ";" s,tk "}" (s+1)]) := by
  let ts := [tk ";" s,tk "}" (s+1)]
  have no {k} (test : ordinary (ThorScalar.ascii k) = false) : tok (token x p) k = false :=
    ThorFamilyCatalog.different hx p test
  have id : identifier (token x p).text = true := ThorFamilyPacket.identifier hx
  have lhs : targets (token x p :: ts) = none := by
    unfold ts; rw [targets,id]; rfl
  have pair : ThorFrontCatalog.together (token x p :: ts) = none := by
    unfold ts; rw [ThorFrontCatalog.together,ThorFrontCatalog.togetherWith,id]; rfl
  have up : updateOp ts = none := by
    unfold ts updateOp
    rw [endOp]; rfl
  have val : values (context lib f) e 4 (token x p::ts) =
      some ([variableAt x p site],ts) := by
    rw [values,evaluate]
    unfold ts
    simp only [ThorFamilyArithmetic.read (ctx:=context lib f) rfl hx valid,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  unfold ts at lhs pair up val
  simp only [statement,lhs,pair,up,no (k:="return") (by decide),no (k:="defer") (by decide),
    Bool.false_and,Bool.false_or,Bool.false_eq_true,ite_false,Option.isNone_none,ite_true,
    Option.map_none,Option.getD_none,List.length_cons,List.length_nil,val,
    Option.bind_eq_bind,Option.bind_some]
  rfl

def init (a : Step) (x : Bytes) (q r : Nat) (tail : Tokens) :=
  token a.literal (q+3) :: term a.op r :: token x (r+2) :: tail

theorem initialized {x e site} (hx : name x) (valid : Points e x site)
    {a : Step} (num : ThorScalar.number a.literal) (op : ThorScalar.supported a.op)
    (lib f q r s ts n) :
    values (context lib f) e (n+1) (init a x q r (tk ";" s::ts)) =
      some ([operation a.op x (q+3) r site],tk ";" s::ts) := by
  rw [values,evaluate]
  simp only [init,List.length_cons,rhs (ctx:=context lib f) rfl hx valid op num,
    Option.bind_eq_bind,Option.bind_some]
  rfl

def row (a : Step) (x : Bytes) (site p q r : Nat) : Trace :=
  {facts := [⟨q+3,r+2+x.length,"Binary",ThorFrontRead.str (term a.op r),"int"⟩],
   refs := [(p,(0,p)),(r+2,(0,site))]}

theorem localRow {x e site used} (hx : name x) (valid : Points e x site)
    (fresh : Vacant e used) {a : Step} (hy : name a.localName) (absent : a.localName ∉ used)
    (num : ThorScalar.number a.literal) (op : ThorScalar.supported a.op) (lib f p q r s ts) :
    statement (context lib f) false e (token a.localName p)
      (tk ":" q :: tk ">" (q+1) :: init a x q r (tk ";" s::ts)) =
      some (row a x site p q r,freeze e a.localName p,tk ";" s::ts) := by
  have no {k} (test : ordinary (ThorScalar.ascii k) = false) :
      tok (token a.localName p) k = false := ThorFamilyCatalog.different hy p test
  have id : identifier (token a.localName p).text = true := ThorFamilyPacket.identifier hy
  have lhs : targets (token a.localName p::tk ":" q::tk ">" (q+1)::init a x q r (tk ";" s::ts)) =
      some ([token a.localName p],true,true,init a x q r (tk ";" s::ts)) := by
    have adj : ThorFrontRead.nextTo (tk ":" q) (tk ">" (q+1)) = true := beq_self_eq_true _
    rw [targets,id,adj]; rfl
  have put : assign 0 e true [token a.localName p] (slots (operation a.op x (q+3) r site)) =
      some (add e a.localName p,{}) := by
    change assign 0 e true _ [(.atom "int" false,none)] = _
    rw [assign]
    simp only [no (k:="_") (by decide),Bool.false_eq_true,ite_false,ite_true,
      (assigned valid fresh hy absent p).1]
    rfl
  have file : (context lib f).key.proc.1 = 0 := rfl
  simp only [statement,lhs,no (k:="return") (by decide),no (k:="defer") (by decide),
    Bool.false_and,Bool.false_or,Bool.false_eq_true,ite_false,Option.isNone_some,
    Option.map_some,Option.getD_some,initialized hx valid num op,Option.bind_eq_bind,
    Option.bind_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,file,put]
  simp only [localSites,List.filterMap_cons,List.forIn_cons,List.zip_cons_cons,
    no (k:="_") (by decide),Bool.false_eq_true,ite_false,List.any_cons]
  rfl

end ThorFamilyLocalTrace
