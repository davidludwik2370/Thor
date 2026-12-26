import ThorFamily

/- Correspondence at the typed packet, before *any* edit is selected.
   Neither the shape predicate nor the packet reader calls the renderer. -/
namespace ThorFamilyPacket
open ThorSemanticSites
open ThorSemanticArithmetic (Plan plan)
open ThorSharedRender (Visit visit probe fallback result)
open ThorFamilyPlan (Stmt Chain)
open ThorFamilyDispatch (changeAt changes)
open ThorInput (word Edit)
open ThorRenderBoundary (tags)
open ThorSharedRoute (key input)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000


-- The general packet vocabulary cannot reject a spelling permitted by
-- the independent grammar. Check the actual excluded list exhaustively.
theorem identifier {s} (ok : ThorScalar.name s) :
    ThorInput.identifier (ThorFamilyLex.enc s) = true := by
  have keywords (xs : List String) (checked : xs.all (fun x =>
      word x == ThorFamilyLex.enc (ThorScalar.ascii x) && ThorScalar.reserved.contains x)) :
      xs.any (word · == ThorFamilyLex.enc s) = false := by
    apply List.any_eq_false.mpr
    intro x m eq
    obtain ⟨same,mem⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked x m)
    have h := congrArg (List.map Nat.toUInt8) ((beq_iff_eq.mp same).symm.trans (beq_iff_eq.mp eq))
    rw [ThorFamilyLex.decode,ThorFamilyLex.decode] at h
    have bad := List.mem_map_of_mem (f:=ThorScalar.ascii) (List.contains_iff_mem.mp mem)
    rw [h] at bad
    simp [ThorScalar.name,bad] at ok
  unfold ThorInput.identifier
  rw [keywords]
  · have underscore : ThorFamilyLex.enc s ≠ word "_" := by
      intro e
      have h := congrArg (List.map Nat.toUInt8) e
      rw [ThorFamilyLex.decode] at h
      subst s
      contradiction
    have rest : (ThorFamilyLex.enc s).all ThorInput.part := by
      apply List.all_eq_true.mpr
      intro c m
      obtain ⟨x,inS,rfl⟩ := List.mem_map.mp m
      exact (ThorFamilyLex.atomPart (List.all_eq_true.mp (ThorScalar.name_letters ok) x inS)).1
    have lead : (ThorFamilyLex.enc s).head?.any ThorInput.letter = true := by
      cases s with
      | nil => contradiction
      | cons b bs =>
        have h : ThorScalar.letter b = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
        change ThorInput.letter b.toNat = true
        simp [ThorScalar.letter,UInt8.le_iff_toNat_le] at h
        simp [ThorInput.letter]
        omega
    simp [lead,rest,underscore]
  · decide +kernel

def walk (f : File) (p : Plan) := ThorRenderSteps.nested true (tags f true)
  (fun _ _ => false) (probe f p) (fallback f) (fun _ _ => ((),.error ()))

theorem atSite {f : File} (p : Plan) (n fuel k o)
    (valid : n < f.w.length) (tag : kind f n = k) (operation : op f n = o) :
    visit (walk f p (fuel+1)) n =
      (ThorRenderSteps.dispatch true k o true (fun _ => false)
        (probe f p (walk f p fuel) ⟨n,valid⟩)
        (fallback f (walk f p fuel) ⟨n,valid⟩) ()).2.toOption := by
  simp only [visit,dite_eq_left valid,walk,ThorRenderSteps.nested,tags,tag,operation]

theorem operand {f : File} (p : Plan) (n : Nat) (valid : n < f.w.length)
    (tag : kind f n = "Binary") (operation : op f n = "+" ∨ op f n = "-" ∨ op f n = "*") :
    visit (walk f p 1) n = some [] := by
  rcases operation with h|h|h <;> rewrite [atSite p _ 0 _ _ valid tag h] <;>
    change (fallback f (walk f p 0) ⟨n,valid⟩ ()).2.toOption = some [] <;>
    simp [fallback,tag,Except.toOption]

-- These conditions describe nodes and their source spans. The binary
-- operator must be the very operator selected by the token derivation.
def line (f : File) (n : Nat) (s : Stmt) : Bool :=
  match ThorFrontResolve.ids f.l n, group f n "values" with
  | [x],some [v] =>
    n < f.w.length && kind f n == "Declaration" && op f n == "" &&
    (site f x).last+2 == s.marker && f.bytes[s.marker]? == some 62 &&
    v < f.w.length && kind f v == "Binary" && ThorScalar.supported s.op &&
    op f v == String.singleton (Char.ofNat s.op.toNat)
  | _,_ => false

theorem declaration {f n s} (p : Plan) (ok : line f n s) :
    visit (walk f p 2) n = some [changeAt s] := by
  unfold line at ok
  split at ok
  next x v names value =>
    simp only [Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨bound,tag⟩,o⟩,position⟩,marker⟩,child⟩,k⟩,supported⟩,op⟩ := ok
    have allowed : ThorSemanticSites.op f v = "+" ∨ ThorSemanticSites.op f v = "-" ∨
        ThorSemanticSites.op f v = "*" := by
      rw [op]
      simp [ThorScalar.supported] at supported
      rcases supported with (a|a)|a <;> rw [a] <;> decide
    rewrite [atSite p _ 1 _ _ bound tag o]
    change (fallback f (walk f p 1) ⟨n,bound⟩ ()).2.toOption = _
    simp [fallback,tag,names,value,position,marker,guard,operand p _ child k allowed]
    rfl
  · contradiction

def positions (f : File) (p : Plan) (last : Nat) : List Stmt → List Nat → Bool
  | [],[i] => i < f.w.length && i == p.last && kind f i == "Return" &&
      op f i == "" && (site f i).first == last
  | x::xs,i::is => line f i x && positions f p last xs is
  | _,_ => false

theorem sequence {f p last ss ns} (ok : positions f p last ss ns) :
    ns.mapM (visit (walk f p 2)) =
      some (ss.map (fun s => [changeAt s]) ++ [[⟨last,last,word "return "⟩]]) := by
  induction ss generalizing ns with
  | nil =>
    match ns with
    | [] | _::_::_ => simp [positions] at ok
    | [i] =>
      simp only [positions,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨bound,rfl⟩,tag⟩,o⟩,pos⟩ := ok
      rewrite [List.mapM_cons,atSite p _ 1 _ _ bound tag o,← pos]
      simp only [probe,beq_self_eq_true]
      rfl
  | cons s ss ih =>
    cases ns with
    | nil => simp [positions] at ok
    | cons i is =>
      rw [positions,Bool.and_eq_true_iff] at ok
      rewrite [List.mapM_cons,declaration p ok.1,ih ok.2]
      rfl

def block (f : File) (p : Plan) (c : Chain) :=
  p.body < f.w.length && kind f p.body == "Block" && op f p.body == "" &&
    positions f p c.last c.lines (children f p.body)

theorem dispatched {f p c} (ok : block f p c) :
    ThorSharedRender.edits true true f p = some (changes c) := by
  simp only [block,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨bound,tag⟩,o⟩,stmts⟩ := ok
  change visit (walk f p 3) p.body = _
  rewrite [atSite p _ 2 _ _ bound tag o]
  simp only [probe,beq_self_eq_true]
  change (result (((children f p.body).mapM (visit (walk f p 2))).map List.flatten)).toOption = _
  have flat (xs : List Stmt) : (xs.map (fun s => [changeAt s])).flatten = xs.map changeAt := by
    induction xs with
    | nil => rfl
    | cons a as ih => simp [ih]
  rw [sequence stmts]
  simp [result,changes,List.flatten_append,flat,Except.toOption]

-- Inspect the unedited typed file. Each required field is either a source
-- byte, a typed lookup, a property of the tree, or an original site.
def aligned (raw : List Nat) (q : ThorFamilyPlan.Plan)
    (sig : ThorSemanticBoundary.Signatures) (f : File) (thor : Bool) : Bool := Id.run do
  let entry :: _ := children f 0 | return false
  let some [id] := group f entry "values" | return false
  let some p := plan f id | return false
  let start := (site f id).first
  let some [(_,size)] := sig.lookup ⟨(0,start),[]⟩ | return false
  let pivot := (site f p.body).first+2
  let shadow := f.w.any fun row => row.kind == "Ident" && row.name == "type_of"
  return thor && f.bytes == raw && id == q.owner && start == q.start && pivot == q.splitAt &&
    f.bytes[pivot-1]? == some 10 && size.bytes == 8 && size.alignment == 8 && size.cells == 1 &&
    p.input == id+5 && p.result == id+5+3 && shadow == q.qual &&
    ThorSharedRender.decode (bytesAt f p.param) == q.param && block f p q.chain

def tree (lib : Bool) (u : ThorScalar.File) :=
  let s := ThorScalar.text .thor lib u
  ThorJoinShared.withFile true ThorSharedRender.params (key lib) (input s) false
    (aligned (ThorFamilyLex.enc s) (ThorFamilyPlan.derived lib u))

theorem lowered {raw q sig f thor} (h : aligned raw q sig f thor) :
    ThorSharedRender.render true sig f thor = some
      ⟨raw,q.start,q.splitAt,changes q.chain,q.param,q.qual,q.owner,q.owner+5,q.owner+5+3⟩ := by
  have pureId (v : Bool) : (pure v : Id Bool) = v := rfl
  simp only [aligned,Id.run,pureId] at h
  split at h <;> try contradiction
  next entry tail childrenEq =>
    split at h <;> try contradiction
    next id procEq =>
      split at h <;> try contradiction
      next p planEq =>
        split at h <;> try contradiction
        next out sz sigEq =>
          simp only [Bool.and_eq_true_iff,beq_iff_eq] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨active,bytes⟩,ident⟩,start⟩,pivot⟩,newline⟩,
            width⟩,alignment⟩,cells⟩,paramTy⟩,outTy⟩,qual⟩,spelling⟩,body⟩ := h
          simp only [ThorSharedRender.render,childrenEq,procEq,planEq,sigEq,active,
            Option.bind_eq_bind,Option.bind_some,guard,↓reduceIte,Option.pure_def,
            width,alignment,cells,beq_self_eq_true,Bool.true_and,newline,dispatched body]
          rw [qual,spelling,paramTy,outTy,bytes,start,pivot,ident]

theorem agreement {lib u} (ok : ThorScalar.admissible lib u)
    (size : (ThorScalar.text .thor lib u).length ≤ 65536) (facts : tree lib u) :
    ThorFamily.agrees lib (ThorScalar.text .thor lib u) := by
  rw [ThorFamily.agrees,ThorFamily.projected ok size]
  dsimp only [tree,ThorJoinShared.withFile,ThorSharedRender.params] at facts
  dsimp only [ThorSharedRender.packet,ThorJoinShared.withFile,ThorSharedRender.params]
  split at facts <;> try contradiction
  next data a =>
    split at facts <;> try contradiction
    next h b =>
      split at facts <;> try contradiction
      next c =>
        split at facts <;> try contradiction
        next f d =>
          simp only [c]
          exact lowered facts

-- The sole remaining frontend premise for the original general reader.
-- No edited spans, assembled bytes, replay or compilation result appear
-- in the premise. The conclusion uses the original directory translator.
theorem correct {d salt} (managed : ThorIndexPublish.Tracked ThorSharedRoute.scope d)
    (freshName : ThorSharedOutput.validSalt salt)
    (frontend : ∀ lib u, ThorScalar.admissible lib u = true →
      (ThorScalar.text .thor lib u).length ≤ 65536 → tree lib u = true)
    (W : Type) (w es slot) :
    ThorBoundary.Correct (ThorFamily.programs W) (ThorFamily.outputModel W salt)
      (ThorSharedPilot.translate w d salt es slot) := by
  intro r s valid
  obtain ⟨t,output,meaning⟩ := ThorFamily.correct managed freshName W w es slot r s valid
  change r = ThorSharedRoute.request r.object r.history ∧ s.length ≤ 65536 ∧
    ∃ f, ThorScalar.admissible r.object f = true ∧ ThorScalar.text .thor r.object f = s at valid
  obtain ⟨_,size,f,ok,rfl⟩ := valid
  have files : ThorSharedRoute.present (ThorSharedPilot.directory w (ThorScalar.text .thor r.object f))
      (ThorScalar.text .thor r.object f) := ⟨rfl,rfl,rfl⟩
  have ready := ThorSharedRoute.availableWith _ (ThorFamily.edits ok size) files salt es slot d
  have matchesPlan := ThorFamily.bridge ok size (agreement ok size (frontend _ _ ok size))
  have built := ThorSharedRoute.available matchesPlan files salt es slot d
  refine ⟨t,?_,meaning⟩
  unfold ThorFamily.translate at output
  unfold ThorSharedPilot.translate
  rw [built,← ready]
  exact output

open ThorScalar (text admissible read exact_read)
open ThorSharedRoute (matchesFile present available consumeDir)

-- Factor the unmodified full replay into a byte/command check and
-- exactly one additional obligation on the original reader. This holds
-- even on malformed or oversized inputs and a failed frontend.
theorem replay_factor (lib salt s raw args) :
    ThorSharedPilot.replay lib salt s raw args = true ↔
      ThorFamily.replay lib salt s raw args = true ∧
      ∃ u, read .thor lib s = some u ∧ matchesFile lib u := by
  cases e : read .thor lib s with
  | none => simp [ThorSharedPilot.replay,e]
  | some u =>
    obtain ⟨ok,rfl⟩ := exact_read.mp e
    by_cases size : (text .thor lib u).length ≤ 65536
    · cases valid : ThorSharedOutput.validSalt salt <;>
        simp [ThorSharedPilot.replay,ThorSharedPilot.compare,ThorFamily.replay,e,size,valid,Nat.not_lt_of_ge size,
          ThorFamily.edits ok size,ThorSharedRender.printed,matchesFile]
    · simp [ThorSharedPilot.replay,ThorSharedPilot.compare,ThorFamily.replay,e,size,Nat.lt_of_not_ge size]

-- Recover both directions for the original reader on each typed
-- instance. No assumption about the frontend on any other file.
theorem replay_iff {lib u salt w d} (ok : admissible lib u)
    (size : (text .thor lib u).length ≤ 65536) (facts : tree lib u)
    (files : present w (text .thor lib u)) (freshName : ThorSharedOutput.validSalt salt)
    (es slot raw args) :
    ThorSharedPilot.replay lib salt (text .thor lib u) raw args = true ↔
      ∃ c final, ThorSharedRoute.build lib salt es slot w d = some (c,final) ∧
        c.2.1 = args ∧ consumeDir c final = some raw := by
  have plan := ThorFamily.bridge ok size (agreement ok size facts)
  have ready := available plan files salt es slot d
  have projected := ThorSharedRoute.availableWith _ (ThorFamily.edits ok size) files salt es slot d
  have reads : read .thor lib (text .thor lib u) = some u := exact_read.mpr ⟨ok,rfl⟩
  rw [replay_factor,ThorFamily.replay_iff (d:=d) ok size files freshName es slot]
  simp only [projected,ready,and_iff_left (show ∃ f, read .thor lib (text .thor lib u) = some f ∧
    matchesFile lib f from ⟨u,reads,plan⟩)]
end ThorFamilyPacket
