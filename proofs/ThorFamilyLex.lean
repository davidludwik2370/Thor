import ThorScalar
import ThorInput

/- Source positions and virtual semicolons for any admitted chain. The
   scanner sees only the file bytes, including the ordinary entry point. -/
namespace ThorFamilyLex
open ThorScalar
open ThorFrontLex (lex ends line)
open ThorInput (Token Tokens word part flush continuingWords)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def enc (s : Bytes) := s.map UInt8.toNat

theorem joined (x y : Bytes) : enc (x ++ y) = enc x ++ enc y := List.map_append
theorem length (x : Bytes) : (enc x).length = x.length := List.length_map _
theorem decode (x : Bytes) : (enc x).map Nat.toUInt8 = x := by
  simp [enc,Function.comp_def]

theorem atomPart {b} (h : atom b) : part b.toNat = true ∧ b.toNat ≠ 47 := by
  simp [atom,digit,letter,UInt8.le_iff_toNat_le,← UInt8.toNat_inj] at h
  simp [part,ThorInput.digit,ThorInput.letter]
  omega

theorem eat {s} (good : List.all s atom) (cs p w ts) :
    lex (enc s ++ cs) p w ts .code =
    lex cs (p+s.length) ((enc s).reverse ++ w) ts .code := by
  induction s generalizing p w with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp good
    have a := (atomPart h).1
    have d := (atomPart h).2
    have hash : b.toNat ≠ 35 := by intro eq; rw [eq] at a; contradiction
    rw [show enc (b :: rest) = b.toNat :: enc rest by rfl,List.cons_append]
    have step (bs : List Nat) : lex (b.toNat::bs) p w ts .code =
        lex bs (p+1) (b.toNat::w) ts .code := by
      match bs with
      | [] | [_] => rw [lex.eq_15] <;> simp [a,d,hash]
      | _::_::_ => rw [lex.eq_14] <;> simp [a,d,hash]
    rw [step]
    simp only [ih t,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.length_cons]
    rw [Nat.add_right_comm p 1,Nat.add_assoc]


def Whole (s : Bytes) : Prop := s.all atom = true ∧ s ≠ []

theorem whole {s} (h : name s) : Whole s := by
  exact ⟨name_letters h,by intro e; subst s; simp [name] at h⟩

theorem integer {s} (h : number s) : Whole s := by
  simp [number] at h
  exact ⟨List.all_eq_true.mpr fun b m => by
    simp [atom,h.1.2 b m],h.1.1.1⟩

theorem flushed {s} (h : Whole s) (p ts) :
    flush (p+s.length) (enc s).reverse ts = ⟨enc s,p⟩::ts := by
  simp [flush,enc,h.2]

theorem endWord {s} (h : name s) (p ts) :
    line (p+s.length) (⟨enc s,p⟩::ts) = ⟨[59],p+s.length⟩::⟨enc s,p⟩::ts := by
  have keys : continuingWords.all (fun x =>
      word x == enc (ascii x) && reserved.contains x) := by decide +kernel
  have no : continuingWords.any (word · == enc s) = false := by
    apply List.any_eq_false.mpr
    intro x m e
    obtain ⟨same,mem⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp keys x m)
    have eq := (beq_iff_eq.mp same).symm.trans (beq_iff_eq.mp e)
    have eq' := congrArg (List.map Nat.toUInt8) eq
    rw [decode,decode] at eq'
    have bad := List.mem_map_of_mem (f:=ascii) (List.contains_iff_mem.mp mem)
    rw [eq'] at bad
    simp [name,bad] at h
  have hd : (enc s).head?.any part = true := by
    obtain ⟨a,b⟩ := whole h
    cases s with
    | nil => contradiction
    | cons c cs => exact (atomPart (List.all_eq_true.mp a c (by simp))).1
  simp [line,ends,ThorInput.terminal,hd,no]

theorem space {s} (h : Whole s) (cs p ts) :
    lex (enc s ++ 32 :: cs) p [] ts .code =
      lex cs (p+s.length+1) [] (⟨enc s,p⟩::ts) .code := by
  rw [eat h.1,List.append_nil]
  change lex cs _ [] (flush (p+s.length) (enc s).reverse ts) .code = _
  rw [flushed h]

theorem newline {s} (h : name s) (cs p ts) :
    lex (enc s ++ 10 :: cs) p [] ts .code =
      lex cs (p+s.length+1) [] (⟨[59],p+s.length⟩::⟨enc s,p⟩::ts) .code := by
  rw [eat (whole h).1,List.append_nil]
  change lex cs _ [] (line (p+s.length) (flush (p+s.length) (enc s).reverse ts)) .code = _
  rw [flushed (whole h),endWord h]

def next (p : Nat) (x : Bytes) (a : Step) :=
  p+4+a.localName.length+4+a.literal.length+3+x.length+1

def one (p : Nat) (x : Bytes) (a : Step) : Tokens :=
  let q := p+4+a.localName.length+1
  let r := q+3+a.literal.length+1
  [⟨enc a.localName,p+4⟩,⟨[58],q⟩,⟨[62],q+1⟩,⟨enc a.literal,q+3⟩,
    ⟨[a.op.toNat],r⟩,⟨enc x,r+2⟩,⟨[59],r+2+x.length⟩]

def finish (lib : Bool) (p : Nat) (x : Bytes) : Tokens :=
  let q := p+4+x.length
  [⟨enc x,p+4⟩,⟨[59],q⟩,⟨[125],q+1⟩,⟨[59],q+2⟩] ++
    if lib then [] else
    [⟨word "main",q+3⟩,⟨[58],q+8⟩,⟨[58],q+9⟩,⟨word "proc",q+11⟩,
     ⟨[40],q+15⟩,⟨[41],q+16⟩,⟨[123],q+18⟩,⟨[125],q+19⟩,⟨[59],q+20⟩]

def body (lib : Bool) (p : Nat) (x : Bytes) : List Step → Tokens
  | [] => finish lib p x
  | a::as => one p x a ++ body lib (next p x a) a.localName as

theorem indent (cs p ts) :
    lex (enc (ascii "    ") ++ cs) p [] ts .code = lex cs (p+4) [] ts .code := rfl

theorem operator {b} (h : supported b) (cs p ts) :
    lex (b.toNat::32::cs) p [] ts .code = lex cs (p+2) [] (⟨[b.toNat],p⟩::ts) .code := by
  simp [supported] at h
  rcases h with (rfl|rfl)|rfl <;> rfl

theorem readRows {xs used x} (ok : well used xs) (last : name x) (lib p ts) :
    lex (enc (rows .thor lib x xs)) p [] ts .code =
      some (ts.reverse ++ body lib p x xs) := by
  induction xs generalizing used x p ts with
  | nil =>
    rw [rows,joined,joined,show exitText .thor = ascii "    " by rfl,List.append_assoc,indent]
    rw [show enc (suffixText lib) = 10 :: (enc (suffixText lib)).tail by cases lib <;> rfl,
        newline last,body]
    conv => rhs; rw [← List.reverse_reverse (finish lib p x),← List.reverse_append]
    cases lib <;> rfl
  | cons a as ih =>
    simp only [well,Bool.and_eq_true_iff] at ok
    obtain ⟨⟨⟨⟨binder,_⟩,lit⟩,op⟩,tail⟩ := ok
    simp only [rows,joined,List.append_assoc]
    rw [indent,show enc (assignText .thor) = [32,58,62,32] by rfl,List.cons_append,
        space (whole binder)]
    let q := p+4+a.localName.length+1
    let pre := Token.mk [62] (q+1)::⟨[58],q⟩::⟨enc a.localName,p+4⟩::ts
    change lex (enc a.literal ++ 32::a.op.toNat::32::(enc x ++ 10::enc (rows .thor lib a.localName as)))
      (q+3) [] pre .code = _
    rw [space (integer lit),operator op,newline last,ih tail binder,body]
    change some (((one p x a).reverse ++ ts).reverse ++ body lib (next p x a) a.localName as) = _
    rw [List.reverse_append,List.reverse_reverse,List.append_assoc]

def symbolAt (lib : Bool) (f : File) :=
  8 + f.pkg.length + (afterPackage lib).length

def pivot (lib : Bool) (f : File) :=
  symbolAt lib f + f.symbol.length + 7 + f.param.length + 16

def opening (lib : Bool) (pkg : Bytes) : Tokens :=
  let q := 8+pkg.length
  [⟨word "package",0⟩,⟨enc pkg,8⟩,⟨[59],q⟩] ++
    if lib then [⟨[64],q+1⟩,⟨[40],q+2⟩,⟨word "export",q+3⟩,⟨[41],q+9⟩,⟨[59],q+10⟩]
    else []

def signature (p : Nat) (sym arg : Bytes) : Tokens :=
  let q := p+sym.length+1
  let r := q+6+arg.length
  [⟨enc sym,p⟩,⟨[58],q⟩,⟨[58],q+1⟩,⟨word "fn",q+3⟩,⟨[40],q+5⟩,⟨enc arg,q+6⟩,
    ⟨[58],r⟩,⟨word "int",r+2⟩,⟨[41],r+5⟩,⟨[45],r+7⟩,⟨[62],r+8⟩,
    ⟨word "int",r+10⟩,⟨[123],r+14⟩]

def packet (lib : Bool) (f : File) :=
  opening lib f.pkg ++ signature (symbolAt lib f) f.symbol f.param ++
    body lib (pivot lib f) f.param f.steps

theorem beginFile {lib : Bool} {pkg : Bytes}
    (ok : (if lib then name pkg else pkg == ascii "main") = true) (cs) :
    lex (enc (ascii "package ") ++ (enc pkg ++ (enc (afterPackage lib) ++ cs))) 0 [] [] .code =
    lex cs (8+pkg.length+(afterPackage lib).length) [] (opening lib pkg).reverse .code := by
  cases lib
  · change (pkg == ascii "main") = true at ok
    rw [beq_iff_eq.mp ok]
    rfl
  · change lex (enc pkg ++ 10 :: ((enc (afterPackage true)).tail ++ cs)) 8 []
      [⟨word "package",0⟩] .code = _
    rw [newline (s:=pkg) ok]
    rfl

theorem fnPart (p ts cs) :
    lex ([58,58,32,102,110,40]++cs) p [] ts .code =
    lex cs (p+6) [] (⟨[40],p+5⟩::⟨word "fn",p+3⟩::⟨[58],p+1⟩::⟨[58],p⟩::ts) .code := rfl
theorem resultPart (r ts cs) :
    lex ((enc (ascii ": int) -> int {\n")).tail ++ cs) (r+1) [] ts .code =
    lex cs (r+16) [] (⟨[123],r+14⟩::⟨word "int",r+10⟩::⟨[62],r+8⟩::⟨[45],r+7⟩::⟨[41],r+5⟩::⟨word "int",r+2⟩::ts) .code := rfl

theorem arguments {sym arg} (a : name sym) (b : name arg) (cs p ts) :
    lex (enc sym ++ (enc (introText .thor) ++ (enc arg ++
        (enc (ascii ": int) -> int {\n") ++ cs)))) p [] ts .code =
    lex cs (p+sym.length+7+arg.length+16) [] ((signature p sym arg).reverse ++ ts) .code := by
  rewrite [show enc (introText .thor) = 32 :: [58,58,32,102,110,40] by rfl,
      List.cons_append,space (whole a),fnPart,eat (whole b).1,List.append_nil]
  have mark (p w ts bs) : lex (58::bs) p w ts .code =
      lex bs (p+1) [] (⟨[58],p⟩::flush p w ts) .code := rfl
  have colon : enc (ascii ": int) -> int {\n") = 58 :: (enc (ascii ": int) -> int {\n")).tail := rfl
  rewrite [colon,List.cons_append,mark,flushed (whole b),resultPart]
  rfl

theorem scanned {lib f} (ok : admissible lib f) :
    ThorFrontLex.scan (enc (text .thor lib f)) 0 = some (packet lib f) := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨pkg,sym⟩,arg⟩,_⟩,_⟩,tail⟩ := ok
  simp only [ThorFrontLex.scan,text,joined,List.append_assoc]
  rewrite [beginFile pkg,arguments sym arg,readRows tail arg,List.reverse_append,
    List.reverse_reverse,List.reverse_reverse]
  rfl

end ThorFamilyLex
