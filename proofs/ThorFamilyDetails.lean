import ThorFamilyWire
import ThorFamilyGaps

/- Each immutable edit must find its own separator and declaration in
   the *whole* packet. Retain both first-match queries on the unprocessed
   suffix while advancing a byte cursor through the file. -/
namespace ThorFamilyDetails
open ThorFamilyWire (packet)
open ThorFamilyRows (binding body header)
open ThorFamilyApply (before after)
open ThorFamilyMarks (info)
open ThorFamilyLex (enc next pivot symbolAt)
open ThorFamilyParse (raw)
open ThorFrontGrammar (Details gaps recordEdit recordMark storageStart markKind initialDetails finishDetails)
open ThorScalar (Bytes Step File admissible)
open ThorFrontParse (Packet Separator)
open ThorIndexRoute (Span field)
open ThorIndexFrontend (Row Wire)
open ThorInput (Tokens word)
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def sep (k : Nat) (s : Separator) := s.2 == (k,k+1)
def decl (k : Nat) (n : Row) := n.kind == "Declaration" && storageStart n == k
def suffix {α : Type} (key : Nat → α → Bool) (p : Nat) (all rest : List α) :=
  ∀ k, p ≤ k → all.find? (key k) = rest.find? (key k)

theorem advance {α : Type} {key : Nat → α → Bool} {p q : Nat} {all skip rest : List α}
    (h : suffix key p all (skip ++ rest)) (le : p ≤ q)
    (absent : ∀ k, q ≤ k → skip.find? (key k) = none) :
    suffix key q all rest := by
  intro k a
  rw [h k (Nat.le_trans le a),List.find?_append,absent k a]
  rfl

theorem excluded {k q : Nat} {a} (ne : q ≠ k) :
    sep k (a,q,q+1) = false := by simp [sep,ne]

theorem behind (p x a i parent k) (h : next p x a ≤ k) :
    (binding p x a i parent).find? (decl k) = none := by
  have ne : p+4 ≠ k := by unfold next at h; omega
  rw [binding,List.find?_cons_of_neg]
  · rfl
  · change ¬(p+4 == k) = true
    exact fun eq => ne (beq_iff_eq.mp eq)

def spans : Nat → Bytes → List Step → List Span
  | _,_,[] => []
  | p,x,a::as => (p+4,next p x a-1)::spans (next p x a) a.localName as

def add (d : Details) (ss : List Span) : Details :=
  {d with immutables := ss.reverse ++ d.immutables}

theorem atMark {src plan x a p i up ts d rest markers}
    (source : field src (p+4+(a : Step).localName.length+2,p+4+a.localName.length+3) = word ">")
    (side : suffix sep p plan.separators
      ((p+4,p+4+a.localName.length+2,p+4+a.localName.length+3)::markers))
    (tree : suffix decl p plan.input.raw (binding p x a i up ++ rest)) :
    recordEdit src plan ts d (p+4+a.localName.length+2,p+4+a.localName.length+3,"=") =
      some (add d [(p+4,next p x a-1)]) := by
  let lo := p+4+a.localName.length+2
  have eq : plan.separators.find? (sep lo) = some (p+4,lo,lo+1) := by
    rw [side lo (by unfold lo; omega),List.find?_cons]
    simp [sep,lo]
  let r := (binding p x a i up).head (by simp [binding])
  have found : plan.input.raw.find? (decl (p+4)) = some r := by
    rw [tree (p+4) (by omega)]
    apply List.find?_cons_of_pos
    change (p+4 == p+4) = true
    simp
  have endEq : r.span.2 = next p x a-1 := by
    change p+4+a.localName.length+4+a.literal.length+1+2+(enc x).length = _
    rw [ThorFamilyLex.length]
    unfold next; omega
  simp only [recordEdit,source]
  change recordMark plan ts lo (lo+1) d .immutable = _
  unfold sep at eq
  unfold decl at found
  simp only [recordMark,eq,Option.bind_eq_bind,Option.bind_some,found,endEq]
  rfl


theorem readAll (xs : List Step) (lib : Bool) (src plan ts rest markers up)
    (x : Bytes) (p i d) (pre : Bytes) (pos : pre.length = p)
    (source : src = enc (pre ++ ThorScalar.rows .thor lib x xs))
    (side : suffix sep p plan.separators ((info p x xs).separators ++ markers))
    (tree : suffix decl p plan.input.raw (body p x xs i up ++ rest)) :
    (info p x xs).edits.foldlM (recordEdit src plan ts) d = some (add d (spans p x xs)) := by
  induction xs generalizing x p pre i d with
  | nil => rfl
  | cons a as ih =>
    let lo := p+4+a.localName.length+2
    let more := pre ++ before a
    have loc : more.length = lo := by
      simp only [more,before,List.length_append,pos,lo,Nat.add_assoc]
      rfl
    have split : src = enc (more ++ ([62] ++ (after a x ++ ThorScalar.rows .thor lib a.localName as))) := by
      simp only [source,ThorScalar.rows,more,before,after,List.append_assoc]; rfl
    have here : field src (lo,lo+1) = word ">" := by
      rw [split,field,ThorFamilyLex.joined]
      simp only [← loc,← ThorFamilyLex.length more,List.drop_left,Nat.add_sub_cancel_left]
      rfl
    simp only [info,List.cons_append] at side
    simp only [body,List.append_assoc] at tree
    have nextSep : suffix sep (next p x a) plan.separators
        ((info (next p x a) a.localName as).separators ++ markers) := by
      refine advance (skip:=[(p+4,lo,lo+1)]) side (by unfold next; omega) ?_
      intro k h
      rw [List.find?_cons,excluded (by unfold lo next at *; omega)]
      rfl
    have nextBody := advance tree (by unfold next; omega) (behind p x a i up)
    have recRead := ih a.localName (next p x a) (i+5) (add d [(p+4,next p x a-1)])
      (more ++ [62] ++ after a x) (by
        simp only [List.length_append,loc,after,List.length_cons,List.length_nil]
        unfold next lo; omega) (by rw [split]; simp only [List.append_assoc]) nextSep nextBody
    rw [info,List.foldlM_cons,atMark (ts:=ts) (d:=d) here side tree]
    simp only [Option.bind_eq_bind,Option.bind_some,recRead]
    simp [spans,add,List.append_assoc]

theorem top (lib f) :
    let p := pivot lib f
    let i := (ThorFamilyPlan.derived lib f).owner
    let b := ThorFamilyBody.close p f.param f.steps
    suffix decl p (packet lib f).input.raw
      (body p f.param f.steps (i+10) (i+9) ++
        if lib then [] else ThorFamilyRows.entry b (15+f.steps.length*5)) := by
  intro p i b k h
  have ne : symbolAt lib f ≠ k := by unfold p pivot at h; omega
  have skip : (header lib f).find? (decl k) = none := by
    cases lib <;> rw [header] <;>
      simp only [ite_true,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append] <;>
      rw [List.find?_cons_of_neg (by exact Bool.false_ne_true),List.find?_cons_of_neg] <;>
      first | rfl | exact fun eq => ne (beq_iff_eq.mp eq)
  change (ThorFamilyRows.rows lib f).find? (decl k) = _
  rw [ThorFamilyRows.rows,List.append_assoc,List.find?_append,skip]
  rfl

theorem separators (lib f) :
    let p := pivot lib f
    let b := ThorFamilyBody.close p f.param f.steps
    suffix sep p (packet lib f).separators
      ((info p f.param f.steps).separators ++ if lib then [] else [(b+2,b+8,b+9)]) := by
  intro p b k h
  let z := symbolAt lib f
  have ne : z+f.symbol.length+2 ≠ k := by unfold z; unfold p pivot at h; omega
  change (((z,z+f.symbol.length+2,z+f.symbol.length+3)::_).find? (sep k)) = _
  rw [List.find?_cons,excluded ne]


theorem edits (lib f ts d) :
    (packet lib f).edits.foldlM (recordEdit (raw lib f) (packet lib f) ts) d =
      some (add d (spans (pivot lib f) f.param f.steps)) := by
  obtain ⟨file,_,pos⟩ := ThorFamilyApply.cuts lib f
  have all := readAll f.steps lib (raw lib f) (packet lib f) ts _ _ _ f.param _ _ d
    (ThorFamilyApply.top lib f) pos (by rw [raw,file]) (separators lib f) (top lib f)
  let k := (ThorFamilyPlan.derived lib f).start
  have other : ∀ d, recordEdit (raw lib f) (packet lib f) ts d (k,k+2,"proc") = some d := by
    intro d
    have kind (bs) : markKind bs "proc" = .other := by simp [markKind]
    simp [recordEdit,kind,recordMark]
  change List.foldlM _ _ ((info (pivot lib f) f.param f.steps).edits ++ [(k,k+2,"proc")]) = _
  rw [List.foldlM_append,all]
  simp [other]

def positions (lib : Bool) (f : File) : Details :=
  {initialDetails (ThorFamilyLex.packet lib f) [] with
    immutables := spans (pivot lib f) f.param f.steps}

theorem parsed {lib f} (ok : admissible lib f) :
    ThorFrontGrammar.details (raw lib f) (packet lib f) = some (positions lib f) := by
  have bare : ThorFrontGrammar.embeddedFields (raw lib f) (packet lib f) = some [] := by rfl
  have header : ThorFrontParse.fileStart (raw lib f) = 0 := by rfl
  have lexed : ThorFrontLex.scan (raw lib f) 0 = some (ThorFamilyLex.packet lib f) :=
    ThorFamilyLex.scanned ok
  have gap : gaps 0 (raw lib f) (ThorFamilyLex.packet lib f) = some [] := ThorFamilyGaps.exactGaps ok
  have prefixEmpty : ThorFrontGrammar.prefixDocs (raw lib f) = some [] := by rfl
  simp only [ThorFrontGrammar.details,header,prefixEmpty,List.nil_append,List.drop_zero,lexed,Option.bind_eq_bind,
    Option.bind_some,gap,bare,ThorFrontGrammar.fieldEvents,ThorFrontGrammar.mergeStreams,
    List.isEmpty_nil,Bool.and_self,ite_true,edits]
  simp [positions,initialDetails,finishDetails,add]

end ThorFamilyDetails
