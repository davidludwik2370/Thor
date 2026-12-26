import ThorFamilyBody

/- Derive the file tree of the unmodified shared parser. Everything
   below is computed from the grammar, including the optional attribute,
   statement offsets, the main procedure and the final terminator. -/
namespace ThorFamilyParse
open ThorInput (word Token Tokens)
open ThorFamilyWords (token ident binder)
open ThorFamilyBody (close rest blockTree)
open ThorScalar (File Step Bytes well text admissible)
open ThorFamilyLex (body pivot symbolAt enc)
open ThorFrontParse ThorFrontGrammar
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def formalType (k r : Nat) (x t u : Token) :=
  let args := build "Fields" (x.pos,r) [fieldNode [nameTree x] (nameTree t)]
  let out := build "Fields" (extent u) [fieldNode [] (nameTree u)]
  build "ProcedureType" (k,finish u) [args,out] [("params",args.span),("results",out.span)]

def fnTree (k r a p x xs) (param t u : Token) :=
  let sig := formalType k r param t u
  let block := blockTree a p x xs
  build "Procedure" (k,close p x xs+1) [sig,block]
    [("body",block.span),("type",sig.span)] [("where",[])]

theorem intType (n) : TypeName (tok "int" n) := by
  constructor
  · rfl
  · rfl
  · simp [tok,word]

def rhs (k l m c t r arr u a p x xs lib) :=
  [tok "fn" k,tok "(" l,token x m,tok ":" c,tok "int" t,tok ")" r,
    tok "->" arr,tok "int" u,tok "{" a] ++ body lib p x xs

theorem procedureValue {x used xs} (arg : ThorScalar.name x) (valid : well used xs)
    (k l m c t r arr u a p lib n depth) :
    valueWith (block (depth+1)) (n+1) (rhs k l m c t r arr u a p x xs lib) =
    some (Item.mk (fnTree k r a p x xs (token x m) (tok "int" t) (tok "int" u)),rest lib (close p x xs)) := by
  let f : Formal := ⟨token x m,c,tok "int" t,binder arg m,intType t⟩
  let ts := formals f [] ++ tok ")" r::tok "->" arr::tok "int" u::tok "{" a::body lib p x xs
  let reader := valueWith (block (depth+1)) n
  have sig := signatureRead ts.length reader (tok "fn" k) l f [] r arr (intType u) a (body lib p x xs)
  have read := ThorFamilyBody.blockRead arg valid lib p a depth
  change valueWith _ (n+1) (tok "fn" k::tok "(" l::ts) = _
  rw [valueWith.eq_2]
  unfold readValue
  dsimp only [ts,reader] at sig
  unfold ts
  simp only [List.length_cons,sig,bind,Option.bind_some]
  change (block (depth+1) true (tok "{" a::body lib p x xs) >>= fun (it,after) =>
      some (Item.mk (build "Procedure" (k,it.tree.span.2) [typedSignature k r f [] (tok "int" u),it.tree]
        [("body",it.tree.span),("type",(typedSignature k r f [] (tok "int" u)).span)]
        [("where",[])]),after)) = _
  rw [read]
  rfl

def fnItem (z p : Nat) (f : File) :=
  let q := z+f.symbol.length+1
  let r := q+6+f.param.length
  constant (token f.symbol z) [] (fnTree (q+3) (r+5) (r+14) p f.param f.steps
    (token f.param (q+6)) (tok "int" (r+2)) (tok "int" (r+10))) (q+1)

def definition (lib : Bool) (z p : Nat) (f : File) :=
  ThorFamilyTokens.grouped z f.symbol f.param ++ body lib p f.param f.steps

theorem function {lib f} (ok : admissible lib f) (z p n) :
    topLevel (n+1) (definition lib z p f) =
      some (fnItem z p f,rest lib (close p f.param f.steps)) := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨_,sym⟩,arg⟩,_⟩,_⟩,steps⟩ := ok
  let q := z+f.symbol.length+1
  let r := q+6+f.param.length
  let bs := rhs (q+3) (q+5) (q+6) r (r+2) (r+5) (r+7) (r+10) (r+14) p f.param f.steps lib
  have val : value bs.length bs = some (Item.mk (fnTree (q+3) (r+5) (r+14) p f.param f.steps
      (token f.param (q+6)) (tok "int" (r+2)) (tok "int" (r+10))),rest lib (close p f.param f.steps)) :=
    procedureValue arg steps _ _ _ _ _ _ _ _ _ _ _ (bs.length-1) bs.length
  have ord : ThorFamilyWords.ordinary f.symbol := by simp [ThorFamilyWords.ordinary,sym]
  have reg : regular (token f.symbol z) := by
    unfold regular
    repeat' first | apply And.intro | exact ThorFamilyWords.excluded ord z (by decide)
  have name := ident sym z
  have group := Names.one (token f.symbol z) q (by simp [name])
  change topLevel (n+1) ([token f.symbol z,tok ":" q] ++ tok ":" (q+1)::bs) = _
  rw [declared n _ reg name group val (by simp),constantItem]
  rfl

def mainItem (b : Nat) :=
  constant (tok "main" (b+2)) [] (procedure (b+10) (b+15) (b+17) (b+18) []) (b+8)

theorem mainRead (b n) :
    topLevel (n+1) (rest false b).tail = some (mainItem b,[tok ";" (b+19)]) := by
  rfl

def exported (q : Nat) (d : Item) :=
  let .node row cs fs info := d.tree
  let name := tok "export" (q+3)
  let attr := build "Attribute" (q+1,q+10) [nameTree name] [] [("elems",[extent name])]
  let groups := ("attributes",[attr.span])::row.wire.groups.filter (·.1 != "attributes")
  Item.mk (.node {row with span := (q+1,row.span.2), wire := {row.wire with groups}} (attr::cs) fs info)

def prefixTokens (q : Nat) : Tokens :=
  [tok "@" (q+1),tok "(" (q+2),tok "export" (q+3),tok ")" (q+9),tok ";" (q+10)]

theorem exportRead {t xs d tail} (n q) (initial : t.text ≠ word "@") (ok : canMark d = true)
    (read : topLevel n (t::xs) = some (d,tail)) :
    topLevel (n+1) (prefixTokens q ++ t::xs) = some (exported q d,tail) := by
  have attrs : attributes ((prefixTokens q ++ t::xs).length+1) (prefixTokens q ++ t::xs) =
      some ([build "Attribute" (q+1,q+10) [nameTree (tok "export" (q+3))] []
        [("elems",[extent (tok "export" (q+3))])]],t::xs) := by
    have more : attributes (prefixTokens q ++ t::xs).length (t::xs) = some ([],t::xs) := by
      simp only [prefixTokens,List.cons_append,List.nil_append,List.length_cons,attributes.eq_2,
        show expect "@" (t::xs) = none by simp [expect,initial]]
      rfl
    rw [attributes.eq_2]
    change (attributes (prefixTokens q ++ t::xs).length (t::xs) >>= fun (ys,after) =>
      some (build "Attribute" (q+1,q+10) [nameTree (tok "export" (q+3))]
        [] [("elems",[extent (tok "export" (q+3))])]::ys,after)) = _
    rw [more]
    rfl
  change attributed (topLevel n) (prefixTokens q ++ t::xs) = _
  unfold attributed
  cases d with
  | mk tree =>
    cases tree with
    | node row cs fs info =>
      change ["Declaration","Import","ForeignBlock","ForeignImport"].contains row.kind = true at ok
      simp only [attrs,bind,Option.bind_some,read,ok]
      rfl

def declarations (lib : Bool) (f : File) :=
  let it := fnItem (symbolAt lib f) (pivot lib f) f
  if lib then [exported (8+f.pkg.length) it]
  else [it,mainItem (close (pivot lib f) f.param f.steps)]

def afterHeader (lib : Bool) (f : File) :=
  (if lib then prefixTokens (8+f.pkg.length) else []) ++ definition lib (symbolAt lib f) (pivot lib f) f

theorem sequence {lib f} (ok : admissible lib f) :
    Sequence (afterHeader lib f) (declarations lib f) := by
  let b := close (pivot lib f) f.param f.steps
  cases lib
  · refine Sequence.cons (sep:=tok ";" (b+1)) (rest:=(rest false b).tail)
      (function ok _ _ _) rfl ?_ ?_
    · change 9 < (definition false _ _ _).length
      simp [definition,ThorFamilyTokens.grouped]
    · exact .cons (sep:=tok ";" (b+19)) (rest:=[]) (mainRead b _) rfl (by simp [rest]) .empty
  · have a : enc f.symbol ≠ word "@" := by
      have sym : ThorScalar.name f.symbol := by
        simp only [admissible,Bool.and_eq_true_iff] at ok
        exact ok.1.1.1.1.2
      exact ThorFamilyWords.distinct (by simp [ThorFamilyWords.ordinary,sym]) (by decide)
    refine Sequence.cons (sep:=tok ";" (b+1)) (rest:=[]) ?_ rfl ?_ .empty
    · exact exportRead _ _ (t:=token f.symbol (symbolAt true f)) a rfl (function ok _ _ _)
    · simp [afterHeader,prefixTokens]

def raw (lib f) := enc (text .thor lib f)

def tree (lib f) :=
  fileTree (raw lib f) 0 (tok "package" 0) (token f.pkg 8) (declarations lib f)

def packet (lib f) := exportTree (raw lib f) (tree lib f)

theorem parsed {lib f} (ok : admissible lib f) :
    derive (raw lib f) = some (packet lib f) := by
  have legal : (raw lib f).all (fun c => c < 256) = true := by
    apply List.all_eq_true.mpr
    intro c m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    exact decide_eq_true b.toNat_lt
  have header : isName (token f.pkg 8) := by
    have h := ok
    simp only [admissible,Bool.and_eq_true_iff] at h
    have pk := h.1.1.1.1.1
    cases lib
    · change (f.pkg == ThorScalar.ascii "main") = true at pk
      rw [beq_iff_eq.mp pk]; rfl
    · exact ident pk _
  refine sourceTotal (start:=0) (semi:=tok ";" (8+f.pkg.length))
    legal rfl (Nat.zero_le _) (ThorFamilyLex.scanned ok) ?_ ⟨rfl,header,rfl⟩ (sequence ok)
  rw [ThorFamilyTokens.normalized ok]
  cases lib <;> rfl

theorem selected {lib f} (ok : admissible lib f) {filename}
    (thor : thorMode filename false) :
    forFile filename false (raw lib f) = some (packet lib f) := by
  simp [forFile,parsed ok,thor]

end ThorFamilyParse
