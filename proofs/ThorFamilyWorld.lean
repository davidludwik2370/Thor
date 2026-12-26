import ThorFamilyFormals
import ThorFamilyDeclarations

/- Compute the complete world without presupposing any graph, trace or
   signature supplied by the compiler. Procedure keys use the keyword
   offset, which differs from the declaration's name offset. -/
namespace ThorFamilyWorld
open ThorScalar (File Step Bytes admissible)
open ThorFamilyLex (symbolAt pivot next)
open ThorFamilyBody (close)
open ThorFamilyWords (token)
open ThorFamilyDeclarations (lines catalog payload)
open ThorFamilyFormals (tk)
open ThorFrontRead (str tok)
open ThorFrontCatalog ThorFrontDispatch ThorFrontFiles
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def colon (lib : Bool) (f : File) := symbolAt lib f + f.symbol.length + 1
def finish (lib : Bool) (f : File) := close (pivot lib f) f.param f.steps

def decl (lib : Bool) (f : File) : Raw :=
  let z := symbolAt lib f
  ⟨(0,z),"input",str (token f.symbol z),false,[],payload lib f⟩

def entry (b : Nat) : Raw :=
  ⟨(0,b+2),"input","main",false,[],
    [tk "proc" (b+10),tk "(" (b+14),tk ")" (b+15),tk "{" (b+17),tk "}" (b+18)]⟩

def body (lib : Bool) (f : File) : Body :=
  let q := colon lib f
  ⟨decl lib f,(0,q+3),[(q+6,⟨str (token f.param (q+6)),.atom "int" false,.required⟩)],
    [],[],[],[],none,[⟨none,.atom "int" false⟩],[],none,lines (pivot lib f) f.param f.steps⟩

def mainBody (b : Nat) : Body :=
  ⟨entry b,(0,b+10),[],[],[],[],[],none,[],[],none,[tk "}" (b+18)]⟩

def world (lib : Bool) (f : File) : World :=
  let q := colon lib f
  let b := finish lib f
  let sig := Kind.proc ⟨(0,q+3),[⟨str (token f.param (q+6)),.atom "int" false,.required⟩],
    .atom "int" false⟩ []
  let extra := Kind.proc ⟨(0,b+10),[],.atom "void" false⟩ []
  ⟨catalog lib f,[],body lib f :: (if lib then [] else [mainBody b]),
    {decl lib f with payload := sig} :: (if lib then [] else [{entry b with payload := extra}])⟩

theorem endOf (p x xs) :
    (lines p x xs).getLast? = some (tk "}" (close p x xs)) ∧ p ≤ close p x xs ∧
    (lines p x xs).length = 7*xs.length+3 := by
  induction xs generalizing p x with
  | nil => exact ⟨rfl,by simp [close]; omega,rfl⟩
  | cons a xs ih =>
    obtain ⟨last,le,len⟩ := ih (next p x a) a.localName
    rw [lines,close,List.getLast?_append,last]
    refine ⟨rfl,Nat.le_trans ?_ le,?_⟩
    · unfold next; omega
    · simp only [List.length_append,ThorFamilyLex.one,List.length_cons,List.length_nil,len]; omega

theorem first {lib f} (ok : admissible lib f) (c) :
    procedure c (decl lib f) = some (body lib f) := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  have h := ok.1.1.1.2
  let q := colon lib f
  refine ThorFamilyFormals.read (x:=token f.param (q+6)) (ThorFamilyPacket.identifier h)
    (ThorFamilyCatalog.different h _ (by decide)) (ThorFamilyCatalog.different h _ (by decide))
    (ThorFamilyCatalog.different h _ (by decide)) c q (q+6+f.param.length)
    (lines (pivot lib f) f.param f.steps) rfl ?_
  rw [(endOf _ _ _).1]
  rfl

theorem second (c b) : procedure c (entry b) = some (mainBody b) := by
  unfold procedure entry
  rfl

theorem built {lib f} (ok : admissible lib f) :
    assemble (catalog lib f) = some (world lib f) := by
  have eq : (catalog lib f).ds = decl lib f :: if lib then [] else [entry (finish lib f)] := rfl
  let ds := decl lib f :: if lib then [] else [entry (finish lib f)]
  have valid : ds.filter (fun d => active (catalog lib f).flags d.path) = ds := by cases lib <;> rfl
  have records : ds.filter (fun d => (tagOf d).isSome) = [] := by cases lib <;> rfl
  have funcs : ds.filter (fun d => d.payload.head?.any fun p => tok p "proc" || tok p "fn") =
      ds := by cases lib <;> rfl
  have groups : ds.filter (fun d => d.payload[1]?.any (tok · "{")) = [] := by cases lib <;> rfl
  have ps : ds.filter (fun d => !d.payload[1]?.any (tok · "{")) = ds := by cases lib <;> rfl
  rw [assemble,eq,valid]
  simp only [records,funcs,groups,ps]
  unfold ds
  cases lib <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.mapM_cons,first ok,second,
    List.mapM_nil,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  all_goals
    simp only [List.forIn_cons,List.any_cons,beq_self_eq_true,Bool.true_or,Bool.or_true,
      Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false]
    rfl
end ThorFamilyWorld
