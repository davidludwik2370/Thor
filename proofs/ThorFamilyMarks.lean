import ThorFamilyRows
import ThorFamilyApply

/- Recover the complete packet, including the postorder feature tags,
   the separators from the original declarations and the :> edits. -/
namespace ThorFamilyMarks
open ThorFamilyWords (token)
open ThorFamilyLex (enc next pivot symbolAt)
open ThorFamilyBody (close items)
open ThorFamilyParse (raw)
open ThorFamilyPlan (derived)
open ThorScalar (Bytes Step File well admissible)
open ThorInput (word)
open ThorFrontParse
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def info : Nat → Bytes → List Step → Metadata
  | p,x,[] => {features := [⟨"ImplicitReturn",extent (token x (p+4)),some (0,0)⟩]}
  | p,x,a::as =>
    let lo := p+4+a.localName.length+2
    let more := info (next p x a) a.localName as
    {more with
      edits := (lo,lo+1,"=")::more.edits
      separators := (p+4,lo,lo+1)::more.separators, muts := (p+4)::more.muts}

theorem last (src p x) : marks src false false (ThorFamilyBody.exitItem p x).tree =
    info p x [] := by
  simp only [ThorFamilyBody.exitItem,ret,build,nameTree,marks,childMarks,annotations,
    Tree.span,List.map_cons,List.map_nil,info]
  simp [List.lookup]
  <;> rfl

theorem step (src p x) {a : Step} (sym : ThorScalar.supported a.op) :
    let lo := p+4+a.localName.length+2
    marks src false false (ThorFamilyBody.line p x a).tree =
      {edits := [(lo,lo+1,"=")],separators := [(p+4,lo,lo+1)],muts := [p+4]} := by
  cases a with
  | mk name literal op =>
    simp [ThorScalar.supported] at sym
    rcases sym with (rfl|rfl)|rfl <;> rfl

theorem statements {xs used} (h : well used xs) (src p x) :
    childMarks src false false ((items p x xs).map Item.tree) = info p x xs := by
  induction xs generalizing used p x with
  | nil =>
    simp only [items,List.map_cons,List.map_nil,childMarks,last src p x]
    rfl
  | cons a as ih =>
    simp only [well,Bool.and_eq_true_iff] at h
    simp only [items,List.map_cons,childMarks,step src p x h.1.2,ih h.2]
    rfl

theorem keyword (lib f) :
    ((raw lib f).drop (derived lib f).start).take 2 = word "fn" := by
  obtain ⟨file,pos,_⟩ := ThorFamilyApply.cuts lib f
  rw [raw,file,ThorFamilyApply.top,ThorFamilyLex.joined,ThorFamilyLex.joined,List.append_assoc,
      ← pos,← ThorFamilyLex.length (ThorFamilyApply.lead lib f),List.drop_left]
  rfl

theorem tail (xs p x pre) (h : (pre : List Nat).length = p) :
    let b := close p x xs
    ((pre ++ enc (ThorScalar.rows .thor false x xs)).drop (b+10)).take 2 = word "pr" := by
  induction xs generalizing p x pre with
  | nil =>
    simp only [close,ThorScalar.rows,ThorFamilyLex.joined,← List.append_assoc]
    have eq : p+4+x.length+1+10 =
        (pre ++ enc (ThorScalar.exitText .thor) ++ enc x).length+11 := by
      simp only [List.length_append,ThorFamilyLex.length,h]
      rfl
    rw [eq,← List.drop_drop,List.drop_left]
    rfl
  | cons a as ih =>
    simp only [close,ThorScalar.rows,ThorFamilyLex.joined,← List.append_assoc]
    apply ih
    simp only [List.length_append,ThorFamilyLex.length,h]
    rfl

theorem entry (f) :
    let b := close (pivot false f) f.param f.steps
    ((raw false f).drop (b+10)).take 2 = word "pr" := by
  obtain ⟨file,_,pos⟩ := ThorFamilyApply.cuts false f
  rw [raw,file,ThorFamilyLex.joined]
  exact tail _ _ _ _ ((ThorFamilyLex.length _).trans pos)


def followed (a b : Metadata) : Metadata :=
  ⟨a.features ++ b.features,a.edits ++ b.edits,a.parts ++ b.parts,
   a.separators ++ b.separators,a.muts ++ b.muts,a.promoted ++ b.promoted,a.extras ++ b.extras⟩

def wrap (m : Metadata) (lo hi : Nat) (fn : Bool) (seps : List Separator := []) : Metadata :=
  let pair : List ThorFrontOverlay.Feature × List Edit :=
    if fn then ([⟨"PureFunction",(lo,hi),some (0,0)⟩],[(lo,lo+2,"proc")]) else ([],[])
  ⟨m.features ++ [] ++ pair.1,m.edits ++ pair.2,m.parts ++ [],
    seps ++ m.separators,m.muts,m.promoted,m.extras⟩

def group (m : Metadata) (src : List Nat) (z j k b : Nat) : Metadata :=
  let block := wrap m 0 0 false
  let pureFn := wrap (followed block {}) k (b+1) (((src.drop k).take 2) == word "fn")
  wrap (followed pureFn {}) 0 0 false [(z,j,j+1)]

def whole (lib : Bool) (f : File) (m : Metadata) : Metadata :=
  let s := raw lib f
  let b := close (pivot lib f) f.param f.steps
  let z := symbolAt lib f
  let first := group m s z (z+f.symbol.length+2) (derived lib f).start b
  let last := group {} s (b+2) (b+8) (b+10) (b+18)
  wrap (followed first (if lib then {} else followed last {})) 0 0 false

theorem extract (lib f) :
    marks (raw lib f) false false (ThorFamilySyntax.root lib f) =
    whole lib f (childMarks (raw lib f) false false
      ((items (pivot lib f) f.param f.steps).map Item.tree)) := by
  cases lib <;> rfl

def expected (lib : Bool) (f : File) : Metadata :=
  let b := close (pivot lib f) f.param f.steps
  let z := symbolAt lib f
  let k := (derived lib f).start
  let m := info (pivot lib f) f.param f.steps
  {m with
    features := m.features ++ [⟨"PureFunction",(k,b+1),some (0,0)⟩]
    edits := m.edits ++ [(k,k+2,"proc")]
    separators := (z,z+f.symbol.length+2,z+f.symbol.length+3)::(m.separators ++
      if lib then [] else [(b+2,b+8,b+9)])}

theorem exactMarks {lib f} (ok : admissible lib f) :
    marks (raw lib f) false false (ThorFamilySyntax.root lib f) = expected lib f := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  rw [extract, statements ok.2]
  cases lib <;> simp only [whole,group,keyword,entry,show (word "pr" == word "fn") = false by decide,
    beq_self_eq_true,wrap,followed,expected,List.append_nil,List.nil_append,List.cons_append,
    ite_true,Bool.false_eq_true,ite_false]

end ThorFamilyMarks
