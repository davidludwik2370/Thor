import ThorGrammarProject

namespace ThorGrammarSource
open ThorGrammarTables ThorGrammarCoverage ThorGrammarProject
open ThorInput ThorFrontLex ThorFrontGrammar ThorFrontParse
open ThorSyntaxPacket (Raw Arena assemble)
open ThorIndexCache (Request Fits Digest ValidAction)
open ThorSyntaxInput (read routeCache)
open ThorSyntaxEvents (Channel)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem padding (pad : Bytes) (ok : ∀ c ∈ pad, horizontal c = true) (p cs ts) :
    lex (pad ++ 10::cs) p [] ts .continuation =
      lex cs (p + pad.length + 1) [] ts .code := by
  induction pad generalizing p with
  | nil => rfl
  | cons c rest ih =>
    have a := ok c (by simp)
    have go := ih (fun n hn => ok n (by simp [hn])) (p+1)
    rw [List.length_cons,show p + (rest.length + 1) + 1 = p+1+rest.length+1 by omega,←go]
    simp only [horizontal,Bool.or_eq_true,beq_iff_eq] at a
    rcases a with (rfl|rfl)|rfl <;> rfl

theorem continuation (pad : Bytes) (ok : ∀ c ∈ pad, horizontal c = true) (p w ts cs) :
    lex (92 :: (pad ++ 10::cs)) p w ts .code =
      lex cs (p+1+pad.length+1) [] (flush p w ts) .code ∧
      gapSpace 92 (pad ++ 10::cs) = true := by
  constructor
  · rw [code _ _ _ (by simp [ordinary])]
    exact padding pad ok _ _ _
  · have drop : (pad ++ 10::cs).dropWhile horizontal = 10::cs := by
      induction pad with
      | nil => rfl
      | cons c xs ih =>
        rw [List.cons_append,List.dropWhile_cons,ite_eq_left (ok c (by simp))]
        exact ih (fun n h => ok n (by simp [h]))
    rw [gapSpace,drop]; rfl

-- The ordinal exported by the SDK is one past the marker for entry zero.
def custom (words : List String) (base code : Nat) :=
  if base < code then words[code-base-1]? else none

theorem customIndex (words : List String) (base i) :
    custom words base (base + (i+1)) = words[i]? := by
  unfold custom
  rw [ite_eq_left (by omega),show base+(i+1)-base-1 = i by omega]

-- Separate *possibilities* for a native kind from the actual operator
-- observed on a node. The inverse cannot in general be recovered from
-- a packet. Never turn an opaque 'Other' into a proved ordinary branch.
def nodeCases (name op : String) :=
  if name == "Unary_Expr" then
    if ["Lt","Lt_Eq","Gt","Gt_Eq","Not_Eq"].contains op then wire.lookup "CaseComparison"
    else wire.lookup "Unary"
  else if name == "Or_Return_Expr" then
    if op == "or_panic" then wire.lookup "OrPanic" else wire.lookup "OrReturn"
  else tooling.lookup name

theorem choices (name op : String) :
    ∀ c, (nodeCases name op).any (·.contains c) →
         (tooling.lookup name).any (·.contains c) := by
  intro c
  by_cases u : name = "Unary_Expr"
  · subst name
    have all : tooling.lookup "Unary_Expr" = some ["syntax/switch","syntax/unary"] := by decide +kernel
    have a : wire.lookup "CaseComparison" = some ["syntax/switch"] := by decide +kernel
    have b : wire.lookup "Unary" = some ["syntax/unary"] := by decide +kernel
    simp only [nodeCases,beq_self_eq_true,ite_true,all,a,b]
    split <;> simp <;> grind
  by_cases r : name = "Or_Return_Expr"
  · subst name
    have all : tooling.lookup "Or_Return_Expr" = some ["syntax/optional","syntax/optional"] := by decide +kernel
    have a : wire.lookup "OrPanic" = some ["syntax/optional"] := by decide +kernel
    have b : wire.lookup "OrReturn" = some ["syntax/optional"] := by decide +kernel
    simp [nodeCases,all,a,b]
  simp [nodeCases,u,r]

def kind (r : ThorIndexFrontend.Row) : Symbol :=
  (.packet,if r.kind == "Other" && ["break","continue","fallthrough"].contains r.op then "Branch" else r.kind)

theorem fallback (r : ThorIndexFrontend.Row) (other : r.kind = "Other") :
    report (kind r) = if ["break","continue","fallthrough"].contains r.op
      then some ["syntax/jump"] else some ["effect/unclassified"] := by
  simp only [kind,other,beq_self_eq_true,Bool.true_and]
  split <;> decide +kernel

def feature (f : ThorFrontOverlay.Feature) : Symbol :=
  if features.contains f.tag then (.overlay,f.tag)
  else if (ThorFrontSyntax.target f.tag).isSome then (.packet,f.tag)
  else (.overlay,f.tag)

theorem overlays (f : ThorFrontOverlay.Feature) :
    status (report (feature f)) ≠ .unknown ↔
      (ThorFrontSyntax.target f.tag).isSome ∨ f.tag ∈ ThorFrontSyntax.layoutOnly := by
  have e : ∀ tag ∈ features, (ThorFrontSyntax.target tag).isSome ∨ tag ∈ ThorFrontSyntax.layoutOnly :=
    by decide +kernel
  have l : ∀ tag ∈ ThorFrontSyntax.layoutOnly, tag ∈ features := by decide +kernel
  have t : ∀ p ∈ ThorFrontSyntax.overlays, p.1 ∉ features → p.1 ∈ domain .packet := by decide +kernel
  rw [recognized,feature]
  split
  · next h => exact iff_of_true (List.contains_iff_mem.mp h) (e _ (List.contains_iff_mem.mp h))
  · next h =>
    split
    · next yes =>
      obtain ⟨val,hv⟩ := Option.isSome_iff_exists.mp yes
      obtain ⟨as,bs,eq,_⟩ := List.lookup_eq_some_iff.mp hv
      exact iff_of_true (t (f.tag,val) (by rw [eq]; simp) (mt List.contains_iff_mem.mpr h)) (.inl yes)
    · next no =>
      have absent := mt List.contains_iff_mem.mpr h
      exact iff_of_false absent (fun a => a.elim no (fun ok => absent (l _ ok)))

def editSymbol (src : Bytes) (e : ThorFrontParse.Edit) : Symbol :=
  let text := ThorIndexRoute.field src (e.1,e.2.1)
  let tag := match markKind text e.2.2 with
    | .immutable => "edit/immutable"
    | .scoped => "edit/scoped"
    | .automatic => "edit/metadata"
    | .mutableParam | .readOnlyParam => "edit/field-permission"
    | .other => if text == word "fn" && e.2.2 == "proc" then "edit/procedure" else ""
  (.contract,tag)

def observe (src : Bytes) (a : Arena) :=
  let p := a.1.1
  (a,p.input.raw.map (mark kind),a.2.1.map (mark kind),p.input.features.map (mark feature),
   p.edits.map (mark (editSymbol src)))

-- Preserve both pre- and post-overlay occurrences, every other packet
-- field and the original tags. No assumption on the contents of the cache.
theorem reader {cfg testing forced name key tags p observed} (fits : Fits key)
    (tree : FileEvidence SourceEntry cfg testing forced name key.source tags (some p))
    (positions : PositionEvidence key.source p observed)
    (d : Digest) (bucket : Request → Nat) (enable arena : Bool)
    {actions} (ok : ∀ a ∈ actions, ValidAction a) :
    (routeCache (read cfg testing forced name) key fits d bucket enable arena actions).map
      (observe key.source) = some (assemble (p,observed),p.input.raw.map (mark kind),
        (ThorFrontResolve.rows p.input).map (mark kind),p.input.features.map (mark feature),
        p.edits.map (mark (editSymbol key.source))) ∧
    ThorFrontRoles.Ordered (ThorFrontResolve.rows p.input) := by
  obtain ⟨eq,h⟩ := ThorSyntaxInput.fromGrammar fits tree positions d bucket enable arena ok
  exact ⟨by rw [eq]; rfl,h⟩

theorem speculative (c : Channel) (before rejected committed : List Symbol) :
    ThorSyntaxEvents.run c (· ++ committed.map report)
      (ThorSyntaxEvents.run c (List.take before.length)
        ((before ++ rejected).map report) ThorSyntaxEvents.fields) ThorSyntaxEvents.fields =
      (before ++ committed).map report := by
  simpa using ThorSyntaxEvents.resume c (before.map report) (rejected.map report) (committed.map report)

end ThorGrammarSource
