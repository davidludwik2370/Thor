import ThorFamilyLex
import ThorFrontLookup

/- Project the storage-free integer grammar directly from the shared token
   stream. No File or expected edits are inputs. Each lexical frame is the
   environment increment after one immutable binding, newest first. -/
namespace ThorFamilyPlan
open ThorScalar ThorFamilyLex
open ThorInput (Tokens Token word)
open ThorFrontLookup (Candidate Frame search)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def spell (b : Bytes) := String.ofList (b.map (fun c => Char.ofNat c.toNat))
def binding (x : Bytes) (id : Nat) : Candidate :=
  ⟨spell x,0,id,id,(fun | .ordered | .after => true | _ => false),true⟩

def frames : List Bytes → List Frame
  | [] => []
  | x::xs => [binding x xs.length] :: frames xs

def reads (used : List Bytes) (t : Token) :=
  match used,search (spell (t.text.map Nat.toUInt8)) (frames used) with
  | x::xs,some c => c.slot == xs.length && t.text == enc x
  | _,_ => false

theorem newest (x xs p) : reads (x::xs) ⟨enc x,p⟩ = true := by
  have yes : ∀ k n, ThorFrontLookup.eligible (binding k n) = true := by intros; rfl
  simp only [reads,decode,frames,search,List.filter_cons,show
    (binding x xs.length).spelling = spell x by rfl,beq_self_eq_true,↓reduceIte,
    List.find?_cons,yes]
  simp [binding]

structure Stmt where
  marker : Nat
  op : UInt8
  deriving DecidableEq, Repr

structure Chain where
  lines : List Stmt
  last : Nat
  qual : Bool
  deriving DecidableEq, Repr

def stop (lib : Bool) (ts : Tokens) : Bool :=
  ts.map Token.text == ((finish lib 0 []).drop 2).map Token.text

def resolve (lib : Bool) : Nat → List Bytes → Tokens → Option Chain
  | 0,_,_ => none
  | n+1,used,v::sep::ts =>
    if sep.text == [59] then
      if reads used v && stop lib ts then some ⟨[],v.pos,false⟩ else none
    else match ts with
    | gt::lit::op::arg::semi::rest => do
      let x := v.text.map Nat.toUInt8
      let [b] := op.text | none
      guard (sep.text == [58] && gt.text == [62] && gt.pos == v.pos + v.text.length + 2 &&
        semi.text == [59] && name x && !used.contains x && number (lit.text.map Nat.toUInt8) &&
        supported b.toUInt8 && reads used arg)
      let next ← resolve lib n (x::used) rest
      return ⟨⟨gt.pos,b.toUInt8⟩ :: next.lines, next.last, x == ascii "type_of" || next.qual⟩
    | _ => none
  | _,_,_ => none

def shape (p : Nat) (x : Bytes) : List Step → Chain
  | [] => ⟨[],p+4,false⟩
  | a::as =>
    let tail := shape (next p x a) a.localName as
    ⟨⟨p+4+a.localName.length+2,a.op⟩::tail.lines,tail.last,
      a.localName == ascii "type_of" || tail.qual⟩

theorem resolved {xs x used fuel} (ok : well (x::used) xs)
    (room : xs.length < fuel) (lib p) :
    resolve lib fuel (x::used) (body lib p x xs) = some (shape p x xs) := by
  induction xs generalizing x used fuel p with
  | nil =>
    cases fuel with
    | zero => omega
    | succ n =>
      cases lib <;> simp only [body,finish,List.cons_append,List.nil_append,
        resolve,newest,beq_self_eq_true,↓reduceIte,Bool.true_and] <;> rfl
  | cons a as ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [well,Bool.and_eq_true_iff,Bool.not_eq_true'] at ok
      obtain ⟨⟨⟨⟨binder,fresh⟩,lit⟩,op⟩,tail⟩ := ok
      have h := ih tail (fuel:=n) (by simpa using room) (next p x a)
      simp at fresh
      simp [body,one,resolve,decode,length,binder,fresh.1,fresh.2,lit,op,newest,guard,h,shape] <;> rfl

theorem qualifies (p x as) :
    (shape p x as).qual = (as.map Step.localName).contains (ascii "type_of") := by
  induction as generalizing p x with
  | nil => rfl
  | cons a as ih =>
    simp only [shape,ih,List.map_cons,List.contains_cons]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, beq_iff_eq]; simp only [eq_comm]

structure Plan where
  start : Nat
  splitAt : Nat
  param : Bytes
  qual : Bool
  owner : Nat
  chain : Chain
  deriving DecidableEq, Repr

-- The arena starts with the file, its declaration and name. The export
-- attribute contributes the attribute and its element before the procedure.
def enter (lib : Bool) : Tokens → Option (Nat × Tokens)
  | pkg::x::semi::rest => do
    guard (pkg.text == word "package" && semi.text == [59] &&
      (if lib then name (x.text.map Nat.toUInt8) else x.text == word "main"))
    if lib then
      guard ((rest.take 5).map Token.text == [[64],[40],word "export",[41],[59]])
      return (3+2,rest.drop 5)
    else return (3,rest)
  | _ => none

def readPlan (lib : Bool) (fuel : Nat) (ts : Tokens) : Option Plan := do
  let (owner,tail) ← enter lib ts
  let sym::a::b::fnTok::l::arg::c::input::r::sub::gt::output::brace::rest := tail | none
  guard ([a,b,fnTok,l,c,input,r,sub,gt,output,brace].map Token.text ==
    [[58],[58],word "fn",[40],[58],word "int",[41],[45],[62],word "int",[123]])
  let x := arg.text.map Nat.toUInt8
  let y := sym.text.map Nat.toUInt8
  guard (name x && name y && y != x)
  let chain ← resolve lib fuel [x,y] rest
  guard (!chain.lines.isEmpty)
  return ⟨fnTok.pos,brace.pos+2,x,x == ascii "type_of" || y == ascii "type_of" ||
    chain.qual,owner,chain⟩

def derived (lib : Bool) (f : File) : Plan :=
  ⟨symbolAt lib f+f.symbol.length+4,pivot lib f,f.param,
    (f.param::f.symbol::f.steps.map Step.localName).contains (ascii "type_of"),
    if lib then 5 else 3,shape (pivot lib f) f.param f.steps⟩

theorem entered {lib f} (ok : admissible lib f) (rest) :
    enter lib (opening lib f.pkg ++ rest) = some (if lib then 5 else 3,rest) := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  have h := ok.1.1.1.1.1
  cases lib
  · change (f.pkg == ascii "main") = true at h
    rw [beq_iff_eq.mp h]
    rfl
  · change name f.pkg = true at h
    simp [opening,enter,guard,decode,h]

theorem planned {lib f fuel} (ok : admissible lib f) (room : f.steps.length < fuel) :
    readPlan lib fuel (packet lib f) = some (derived lib f) := by
  have h := entered ok
  simp only [admissible,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨_,sym⟩,arg⟩,distinct⟩,ne⟩,valid⟩ := ok
  have nonempty : (shape (pivot lib f) f.param f.steps).lines.isEmpty = false := by
    cases e : f.steps with
    | nil => rw [e] at ne; contradiction
    | cons => rfl
  have ch := resolved valid room lib (pivot lib f)
  simp only [packet,List.append_assoc,readPlan,h,Option.bind_eq_bind,Option.bind_some,
    signature,List.cons_append,List.nil_append,decode,arg,sym,distinct,ch,nonempty]
  simp [guard,derived,qualifies,Bool.or_assoc]
  exact ⟨rfl,Bool.eq_iff_iff.mpr (by simp only [Bool.or_eq_true, beq_iff_eq,decide_eq_true_eq]; simp only [eq_comm])⟩

theorem enough {lib f} (size : (text .thor lib f).length ≤ 65536) :
    f.steps.length < 65536 := by
  have h := bodySize .thor lib f.param f.steps
  simp only [text,List.length_append] at size
  have a : (ascii "package ").length = 8 := rfl
  omega
end ThorFamilyPlan
