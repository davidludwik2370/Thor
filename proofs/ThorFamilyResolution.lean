import ThorFamilySites

/- Only the inferred signature determines the last layout test. No
   lexical target, proof of a plan or renderer check is a premise. -/
namespace ThorFamilyResolution
open ThorFamilyRegistry
open ThorFamilyReader (file)
open ThorFamilyLex (pivot enc)
open ThorFamilyParse (raw)
open ThorFamilyPlan (derived)
open ThorFamilySelection (expected)
open ThorFamilyFrontend (typed checked)
open ThorSemanticSites (site group bytesAt)
open ThorSemanticBoundary (Signatures)
open ThorScalar (File admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def layout (lib : Bool) (f : File) (sig : Signatures) : Bool :=
  match sig.lookup ⟨(0,(derived lib f).start),[]⟩ with
  | some [(_,size)] => size.bytes == 8 && size.alignment == 8 && size.cells == 1
  | _ => false

theorem newline (lib f) : (file lib f).bytes[pivot lib f-1]? = some 10 := by
  let pre := ThorFamilyApply.lead lib f ++ (ThorScalar.ascii "fn(" ++ f.param ++
    ThorScalar.ascii ": int) -> int {")
  have src : (file lib f).bytes = enc (pre ++ (10 :: ThorScalar.rows .thor lib f.param f.steps)) := by
    change enc (ThorScalar.text .thor lib f) = _
    rw [(ThorFamilyApply.cuts lib f).1]
    simp only [pre,ThorFamilyApply.top,ThorFamilyApply.tail,List.append_assoc]
    rfl
  have len : pivot lib f-1 = (enc pre).length := by
    rw [ThorFamilyLex.length]
    simp only [pre,List.length_append,(ThorFamilyApply.cuts lib f).2.1,derived,pivot,
      show (ThorScalar.ascii "fn(").length = 3 by rfl,
      show (ThorScalar.ascii ": int) -> int {").length = 15 by rfl]
    omega
  rw [src,ThorFamilyLex.joined,len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem aligned {lib f} (ok : admissible lib f) (sig : Signatures) :
    ThorFamilyPacket.aligned (raw lib f) (derived lib f) sig (file lib f) true = layout lib f sig := by
  have top := (ThorFamilyChildren.allSites lib f).1
  have proc : group (file lib f) 1 "values" = some [o lib] := by
    change ((ThorFrontResolve.links (input lib f))[1]?.bind _) = _
    rw [ThorFamilyBindings.top ok]; rfl
  have seg := ThorFamilySignature.segment lib f
  have h := seg.get 0 rfl
  simp only [Nat.add_zero] at h
  have start : (site (file lib f) (o lib)).first = (derived lib f).start := by
    rw [site,ThorFamilyRead.wireEq,ThorFrontResolve.interval,h]; rfl
  have split : (site (file lib f) (expected lib f).body).first+2 = pivot lib f := by
    rw [site,ThorFamilyRead.wireEq,ThorFrontResolve.interval,
      show (expected lib f).body = o lib+9 from rfl,seg.get 9 rfl]
    rfl
  have arg : ThorSharedRender.decode (bytesAt (file lib f) (expected lib f).param) =
      (derived lib f).param := by
    have bytes := (ThorFamilyRead.start ok).bytes
    change bytesAt _ (o lib+4) = _ at bytes
    rw [show (expected lib f).param = o lib+4 from rfl,bytes]
    exact ThorFamilyLex.decode _
  have shadow := ThorFamilyShadow.names ok
  unfold ThorFamilyShadow.shadow at shadow
  have pureId (v : Bool) : (pure v : Id Bool) = v := rfl
  simp only [ThorFamilyPacket.aligned,Id.run,pureId,top,proc,ThorFamilySelection.selected ok,start,
    layout]
  cases sig.lookup ⟨(0,(derived lib f).start),[]⟩ with
  | none => rfl
  | some xs =>
    match xs with
    | [] | _::_::_ => rfl
    | [(_,s)] =>
      have same : (file lib f).bytes = raw lib f := rfl
      have nl : (raw lib f)[pivot lib f-1]? = some 10 := newline lib f
      simp only [split,shadow,arg,ThorFamilySites.aligned ok,nl,same,beq_self_eq_true,
        show (derived lib f).owner = o lib by rfl,show (derived lib f).splitAt = pivot lib f by rfl,
        show (expected lib f).input = o lib+5 by rfl,show (expected lib f).result = o lib+5+3 by rfl,
        Bool.true_and,Bool.and_true]

def obligations (lib : Bool) (f : File) :=
  match typed lib f with
  | none => false
  | some (_,_,_,sig) =>
    match checked lib f with
    | some (.ok _) => layout lib f sig
    | _ => false

theorem equivalent {lib f} (ok : admissible lib f) :
    ThorFamilyPacket.tree lib f = obligations lib f := by
  rw [ThorFamilyFrontend.equivalent ok,ThorFamilyFrontend.obligations,obligations]
  cases typed lib f with
  | none => rfl
  | some x =>
    cases checked lib f with
    | none => rfl
    | some verdict =>
      cases verdict
      · rfl
      · exact aligned ok _

theorem correct {d salt} (managed : ThorIndexPublish.Tracked ThorSharedRoute.scope d)
    (freshName : ThorSharedOutput.validSalt salt)
    (semantics : ∀ lib f, admissible lib f = true →
      (ThorScalar.text .thor lib f).length ≤ 65536 → obligations lib f = true)
    (W : Type) (w es slot) :
    ThorBoundary.Correct (ThorFamily.programs W) (ThorFamily.outputModel W salt)
      (ThorSharedPilot.translate w d salt es slot) :=
  ThorFamilyPacket.correct managed freshName
    (fun lib f ok len => (equivalent ok).trans (semantics lib f ok len)) W w es slot

end ThorFamilyResolution
