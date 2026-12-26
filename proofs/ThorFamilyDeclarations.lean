import ThorFamilyCatalog

/- The catalog scans until the next top-level semicolon, independently
   of the recursive syntax reader. The depth must remain positive at
   every line break inside the fn. -/
namespace ThorFamilyDeclarations
open ThorFamilyLex (next symbolAt pivot enc)
open ThorFamilyWords (token)
open ThorFamilyBody (close)
open ThorFamilyCatalog (image header)
open ThorFrontCatalog (Raw Catalog collectRaw untilSemi readFile)
open ThorFrontRead (str)
open ThorInput (word Token Tokens)
open ThorScalar (Bytes File Step well admissible)
open ThorFrontGrammar (tok)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def lines : Nat → Bytes → List Step → Tokens
  | p,x,[] =>
    [token x (p+4),tok ";" (p+4+x.length),tok "}" (p+4+x.length+1)]
  | p,x,a::as => ThorFamilyLex.one p x a ++ lines (next p x a) a.localName as

def ending (lib : Bool) (b : Nat) := (ThorFamilyBody.rest lib b).tail

theorem skip {depth ts body rest} (t : Token)
    (stop : depth ≠ 0 ∨ ThorFrontRead.tok t ";" = false)
    (left : ThorFrontRead.tok t "{" = false) (right : ThorFrontRead.tok t "}" = false)
    (h : untilSemi depth ts = some (body,rest)) :
    untilSemi depth (t::ts) = some (t::body,rest) := by
  rcases stop with a|a <;> simp [untilSemi,left,right,a,h]

theorem name {s ts body rest} (a : ThorScalar.name s) (p depth)
    (h : untilSemi depth ts = some (body,rest)) :
    untilSemi depth (token s p::ts) = some (token s p::body,rest) :=
  skip _ (.inr (ThorFamilyCatalog.different a p (by decide)))
    (ThorFamilyCatalog.different a p (by decide)) (ThorFamilyCatalog.different a p (by decide)) h

theorem lineBreaks {xs used x} (h : well used xs) (a : ThorScalar.name x) (lib p) :
    untilSemi 1 (ThorFamilyLex.body lib p x xs) =
      some (lines p x xs,ending lib (close p x xs)) := by
  induction xs generalizing x used p with
  | nil =>
    refine name a (p+4) 1 ?_
    cases lib <;> rfl
  | cons s ss ih =>
    simp only [well,Bool.and_eq_true_iff] at h
    obtain ⟨⟨⟨⟨id,_⟩,lit⟩,sym⟩,more⟩ := h
    let q := p+4+s.localName.length+1
    let r := q+3+s.literal.length+1
    simp only [ThorFamilyLex.body,lines,close,ThorFamilyLex.one,List.cons_append,List.nil_append]
    refine name id (p+4) 1 ?_
    refine skip _ (.inl (by decide)) rfl rfl ?_
    refine skip _ (.inl (by decide)) rfl rfl ?_
    have num : ThorFamilyWords.ordinary s.literal := by simp [ThorFamilyWords.ordinary,lit]
    have different {k} (no : ThorFamilyWords.ordinary (ThorScalar.ascii k) = false) :
        ThorFrontRead.tok (token s.literal (q+3)) k = false :=
      beq_eq_false_iff_ne.mpr (ThorFamilyWords.distinct num no)
    refine skip _ (.inl (by decide)) (different (by decide)) (different (by decide)) ?_
    have op : ThorFrontRead.tok ⟨[s.op.toNat],r⟩ "{" = false ∧
        ThorFrontRead.tok ⟨[s.op.toNat],r⟩ "}" = false := by
      simp [ThorScalar.supported] at sym
      rcases sym with (e|e)|e <;> rw [e] <;> exact ⟨rfl,rfl⟩
    exact skip _ (.inl (by decide)) op.1 op.2 (name a (r+2) 1
      (skip _ (.inl (by decide)) rfl rfl (ih more id _)))

def tokens (lib f) :=
  let z := symbolAt lib f
  (ThorFamilyLex.signature z f.symbol f.param).drop 3 ++
    ThorFamilyLex.body lib (pivot lib f) f.param f.steps

def payload (lib f) :=
  let z := symbolAt lib f
  (ThorFamilyLex.signature z f.symbol f.param).drop 3 ++
    lines (pivot lib f) f.param f.steps

theorem split {lib f} (ok : admissible lib f) :
    untilSemi 0 (tokens lib f) = some (payload lib f,
      ending lib (close (pivot lib f) f.param f.steps)) := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  simp only [tokens,payload,ThorFamilyLex.signature,List.drop_succ_cons,List.drop_zero,
    List.cons_append,List.nil_append]
  refine skip _ (.inr rfl) rfl rfl ?_
  refine skip _ (.inr rfl) rfl rfl ?_
  refine name ok.1.1.1.2 _ _ ?_
  iterate 6 refine skip _ (.inr rfl) rfl rfl ?_
  rw [untilSemi]
  have h := lineBreaks ok.2 ok.1.1.1.2 lib (pivot lib f)
  change (untilSemi 1 (ThorFamilyLex.body lib (pivot lib f) f.param f.steps) >>= fun pair =>
    some (Token.mk [123] (symbolAt lib f+f.symbol.length+1+6+f.param.length+14)::pair.1,pair.2)) = _
  rw [h]; rfl

def first (lib : Bool) (f : File) : Tokens :=
  let z := symbolAt lib f
  let q := z+f.symbol.length+1
  token f.symbol z :: tok ":" q :: tok ":" (q+1) :: tokens lib f

theorem unmarked {lib f} (ok : admissible lib f) :
    ThorFrontCatalog.declVisibility false (header lib f).body = some (false,first lib f) := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  cases lib
  · let z := symbolAt false f
    change ThorFrontCatalog.declVisibility _ (⟨enc f.symbol,z⟩::_::_::_::_) = _
    have neq := ThorFamilyCatalog.different ok.1.1.1.1.2 z (k:="@") (by decide)
    simp only [ThorFrontCatalog.declVisibility,ThorFrontRead.visibility,neq,Bool.false_and,
      Bool.false_eq_true,ite_false,List.head?_cons,Option.any_some]
    rfl
  · change some (false,(first true f).dropWhile (ThorFrontRead.tok · ";")) = _
    have neq := ThorFamilyCatalog.different ok.1.1.1.1.2 (symbolAt true f) (k:=";") (by decide)
    simp only [first,token,List.dropWhile_cons,neq,Bool.false_eq_true,ite_false]

def defs (lib : Bool) (f : File) : List Raw :=
  let z := symbolAt lib f
  let b := close (pivot lib f) f.param f.steps
  ⟨(0,z),"input",str (token f.symbol z),false,[],payload lib f⟩ ::
    if lib then [] else
      [⟨(0,b+2),"input","main",false,[],
        [tok "proc" (b+10),tok "(" (b+14),tok ")" (b+15),tok "{" (b+17),tok "}" (b+18)]⟩]

theorem start {lib f} (ok : admissible lib f) :
    ∃ t ts, (header lib f).body = t::ts ∧ ThorFrontRead.tok t ";" = false ∧
      ThorFrontRead.tok t "}" = false ∧ ThorFrontRead.tok t "when" = false := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  cases lib
  · exact ⟨⟨enc f.symbol,symbolAt false f⟩,_,rfl,
      ThorFamilyCatalog.different ok.1.1.1.1.2 _ (by decide),
      ThorFamilyCatalog.different ok.1.1.1.1.2 _ (by decide),
      ThorFamilyCatalog.different ok.1.1.1.1.2 _ (by decide)⟩
  · exact ⟨tok "@" (8+f.pkg.length+1),_,rfl,rfl,rfl,rfl⟩

theorem collect {lib f} (ok : admissible lib f) (n) :
    collectRaw 0 (header lib f) (n+3) [] (header lib f).body = some (defs lib f,[]) := by
  obtain ⟨t,ts,head,a,b,c⟩ := start ok
  have vis := unmarked ok
  rw [head] at vis
  have cut := split ok
  simp only [admissible,Bool.and_eq_true_iff] at ok
  have id := ThorFamilyPacket.identifier ok.1.1.1.1.2
  rw [head,collectRaw]
  simp only [a,b,c,Bool.false_eq_true,ite_false,show (header lib f).localOnly = false by rfl,vis,first,Option.bind_eq_bind,Option.bind_some]
  rw [cut]
  have adjacent (j : Nat) : ThorFrontRead.nextTo (tok ":" j) (tok ":" (j+1)) = true :=
    beq_iff_eq.mpr rfl
  have endMain (b) : collectRaw 0 (header lib f) (n+2) [] (ending false b) =
      some ([⟨(0,b+2),"input","main",false,[],
        [tok "proc" (b+10),tok "(" (b+14),tok ")" (b+15),tok "{" (b+17),tok "}" (b+18)]⟩],[]) := by
    have eq : ThorFrontRead.nextTo (tok ":" (b+7)) (tok ":" (b+8)) = true := adjacent _
    rw [ending,show (ThorFamilyBody.rest false b).tail =
      [tok "main" (b+2),tok ":" (b+7),tok ":" (b+8),tok "proc" (b+10),tok "(" (b+14),
       tok ")" (b+15),tok "{" (b+17),tok "}" (b+18),tok ";" (b+19)] by rfl,collectRaw]
    simp only [ThorFrontCatalog.declVisibility,ThorFrontRead.visibility,List.head?_cons,
      Option.any_some,show ThorFrontRead.tok (tok "main" (b+2)) "@" = false from rfl,
      Bool.false_and,Bool.false_eq_true,ite_false,Option.bind_eq_bind,Option.bind_some,Option.pure_def,eq]
    rfl
  simp only [token,id,adjacent,Option.bind_some]
  cases lib
  · rw [endMain]; rfl
  · rfl

def catalog (lib : Bool) (f : File) : Catalog := ⟨[header lib f],[],defs lib f⟩

theorem read {lib f} (ok : admissible lib f) :
    ThorFrontCatalog.read [header lib f] [] = some (catalog lib f) := by
  have file : readFile (header lib f) 0 = some (defs lib f) := by
    have room : 2 ≤ (header lib f).body.length := by
      cases lib <;> exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le room
    have got := collect ok n
    rw [show n+3 = (header lib f).body.length+1 by omega] at got
    change (do
      let (ds,[]) ← collectRaw 0 (header lib f) ((header lib f).body.length+1) [] (header lib f).body | none
      pure ds) = _
    rw [got]; rfl
  unfold ThorFrontCatalog.read
  simp [List.zipIdx_cons,file,catalog]

end ThorFamilyDeclarations
