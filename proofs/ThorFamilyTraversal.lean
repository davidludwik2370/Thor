import ThorFamilyLocalTrace

/- Every binding consumes a statement and a separator. The last read
   consumes those plus the closing brace. The region budget comes from
   token count and is independent of the graph budget. -/
namespace ThorFamilyTraversal
open ThorFamilyLocalTrace
open ThorFamilyOperands
open ThorFamilyArithmetic (term)
open ThorFamilyFormals (tk)
open ThorFamilyWords (token)
open ThorFamilyDeclarations (lines)
open ThorFamilyLex (next pivot)
open ThorFamilyWorld (colon body world)
open ThorInput (Tokens)
open ThorFrontExpr ThorFrontBodies
open ThorScalar (Bytes Step name well admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def facts : Nat → Bytes → List Step → List Fact
  | _,_,[] => []
  | p,x,a::xs =>
    let q := p+4+a.localName.length+1
    let r := q+3+a.literal.length+1
    ⟨q+3,r+2+x.length,"Binary",ThorFrontRead.str (term a.op r),"int"⟩ ::
      facts (next p x a) a.localName xs

def refs : Nat → Bytes → Nat → List Step → List (Nat × ThorFrontFiles.Location)
  | p,_,site,[] => [(p+4,(0,site))]
  | p,x,site,a::xs =>
    let r := p+4+a.localName.length+1+3+a.literal.length+1
    (p+4,(0,p+4)) :: (r+2,(0,site)) :: refs (next p x a) a.localName (p+4) xs

def trace (p : Nat) (x : Bytes) (site : Nat) (xs : List Step) : Trace := {facts := facts p x xs,refs := refs p x site xs}

theorem sizes (p x site xs) :
    (trace p x site xs).facts.length = xs.length ∧
    (trace p x site xs).refs.length = 2*xs.length+1 := by
  unfold trace
  induction xs generalizing p x site with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨f,r⟩ := ih (next p x a) a.localName (p+4)
    simp only [facts,refs,List.length_cons,f,r,true_and]
    omega

theorem visit {ctx : Context} {x} (hx : name x) (e p ts n tr inner s tail)
    (stmt : statement ctx false e (token x p) ts = some (tr,inner,tk ";" s::tail)) :
    regionAt ctx (n+2) .block {} e (token x p::ts) = do
      let (later,out,r) ← regionAt ctx n .block {} inner tail
      return (join tr later,out,r) := by
  have no {k} (test : ThorFamilyWords.ordinary (ThorScalar.ascii k) = false) :
      ThorFrontRead.tok (token x p) k = false := ThorFamilyCatalog.different hx p test
  rw [regionAt] <;> try (intros; contradiction)
  simp only [no (k:="}") (by decide),no (k:=";") (by decide),
    Bool.false_eq_true,ite_false,plain hx,stmt,Option.bind_eq_bind,Option.bind_some]
  have sep : regionAt ctx (n+1) .block {} inner (tk ";" s::tail) =
      regionAt ctx n .block {} inner tail := by
    rw [regionAt] <;> try (intros; contradiction)
    rfl
  rw [sep]
  rfl

theorem block {xs used x e site} (ok : well used xs) (hx : name x)
    (valid : Points e x site) (fresh : Vacant e used) (lib f p n)
    (enough : 2*xs.length+3 ≤ n) :
    ∃ out, regionAt (context lib f) n .block {} e (lines p x xs) =
      some (trace p x site xs,out,[]) := by
  induction xs generalizing used x e site p n with
  | nil =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by simpa using enough)
    refine ⟨e,?_⟩
    rw [lines,visit hx _ _ _ (m+1) _ _ _ _ (last hx valid lib f (p+4) (p+4+x.length))]
    rw [regionAt] <;> try (intros; contradiction)
    rfl
  | cons a xs ih =>
    simp only [well,Bool.and_eq_true_iff] at ok
    obtain ⟨⟨⟨⟨hy,unused⟩,num⟩,op⟩,more⟩ := ok
    have absent : a.localName ∉ used := by simpa using unused
    simp only [List.length_cons] at enough
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    let q := p+4+a.localName.length+1
    let r := q+3+a.literal.length+1
    let tail := lines (next p x a) a.localName xs
    have stmt := localRow hx valid fresh hy absent num op lib f (p+4) q r (r+2+x.length) tail
    obtain ⟨out,read⟩ := ih more hy (assigned valid fresh hy absent (p+4)).2
      (push fresh hy _) (next p x a) m (by omega)
    refine ⟨out,?_⟩
    change regionAt _ _ _ _ _ (token a.localName (p+4) :: tk ":" q :: tk ">" (q+1) ::
      init a x q r (tk ";" (r+2+x.length)::tail)) = _
    rw [visit hy _ _ _ m _ _ _ _ stmt]
    unfold tail
    rw [read]
    rfl

def start (lib : Bool) (f : ThorScalar.File) : Env :=
  ⟨⟨[],[(label f.param,.atom "int" false)]⟩,[(label f.param,colon lib f+6)],[],[]⟩

def execution (lib f) := trace (pivot lib f) f.param (colon lib f+6) f.steps

theorem run {lib f} (ok : admissible lib f) :
    initial (context lib f) = some (start lib f) ∧
    readBody (context lib f) (start lib f) = some (execution lib f,[]) := by
  refine ⟨rfl,?_⟩
  simp only [admissible,Bool.and_eq_true_iff] at ok
  have ready : Points (enter (start lib f)) f.param (colon lib f+6) := by
    simp [Points,enter,start,ThorFrontScope.enter,ThorFrontScope.resolve,ThorFrontScope.visible]
  let n := (body lib f).code.length + 1
  have enough : 2*f.steps.length+3 ≤ n := by
    unfold n body
    simp only [(ThorFamilyWorld.endOf _ _ _).2.2]
    omega
  obtain ⟨out,h⟩ := block ok.2 ok.1.1.1.2 ready (fun _ _ _ => rfl) lib f (pivot lib f) n enough
  have rs : statements (context lib f) n (start lib f) (body lib f).code =
      some (execution lib f,[]) := by
    rw [statements,show (body lib f).code = lines (pivot lib f) f.param f.steps from rfl,h]
    rfl
  unfold n at rs
  simp only [readBody,show (context lib f).body = body lib f from rfl,rs]
  rfl
end ThorFamilyTraversal
