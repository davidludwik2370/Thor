import P3GeneralDialect
import P3GeneralSurface

namespace Production.Standard.General.Reference.Surface
open PartC
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000

-- File selection can erase a prologue but cannot change any byte
-- following the package identifier. Use the same marker predicate as
-- the independent grammar, even for an overlay or a tab separator.
theorem selectedMarker (u : Selection.Unit) (atName : Nat) (later : u.offset ≤ atName) :
    Packages.marked u.body atName =
      ThorGrammarProject.usesMarker (u.original.raw.drop atName) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le later
  rw [Packages.Migration.marker,← List.drop_drop,Selection.sameSuffix,List.drop_drop]

theorem packageMarker {file raw uses rows native}
    (parsed : fileParts file raw = some (uses,rows,native)) :
    ∃ (tokens pkg : Terms) (after : List Terms) (identifier : Calls.Node),
      Calls.tokens file raw = some tokens ∧
      (if tokens.any (·.text == "@") then do
        pure ((← Notices.sections raw (tokens.length+1) tokens).map Prod.fst)
       else some (Calls.split ";" tokens)) = some (pkg::after) ∧
      pkg.map Calls.Node.text = ["package","main"] ∧
      pkg.getLast? = some identifier ∧
      native = ThorGrammarProject.usesMarker (raw.drop identifier.site.2.2) := by
  unfold fileParts at parsed
  obtain ⟨tokens,scan,rest⟩ := Option.bind_eq_some_iff.mp parsed
  extract_lets finish at rest
  have partsReady : ∃ parts, (if tokens.any (·.text == "@") then do
      pure ((← Notices.sections raw (tokens.length+1) tokens).map Prod.fst)
      else some (Calls.split ";" tokens)) = some parts ∧ finish parts = some (uses,rows,native) := by
    split at rest
    · obtain ⟨ss,ssEq,ok⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨ss.map Prod.fst,by simp [*],ok⟩
    · exact ⟨Calls.split ";" tokens,by simp [*],rest⟩
  obtain ⟨parts,segments,ok⟩ := partsReady
  unfold finish at ok
  cases parts with
  | nil => contradiction
  | cons pkg after =>
    obtain ⟨_,named,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨k,last,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    refine ⟨tokens,pkg,after,k,scan,segments,?_,last,Packages.Migration.marker _ _⟩
    by_cases good : pkg.map Calls.Node.text = ["package","main"]
    · exact good
    · simp [guard,good,failure] at named

theorem declarationMode {opened unit native xs row goals tags}
    (ok : fileDeclaration opened unit native xs = some (row,goals,tags)) :
    row.nativeBounds = native ∧ row.raw = unit.original.raw := by
  unfold fileDeclaration at ok
  obtain ⟨_,_,f⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,f⟩ := Option.bind_eq_some_iff.mp f
  obtain ⟨_,_,f⟩ := Option.bind_eq_some_iff.mp f
  obtain ⟨_,_,f⟩ := Option.bind_eq_some_iff.mp f
  cases f
  exact ⟨rfl,rfl⟩

theorem endpointPolicy (n item i) (h : i < (0 : Int)) :
    constantEndpoint n item true i = none := by
  simp [constantEndpoint,guard,Int.not_le.mpr h,failure]

theorem commonPositive (n item i) (h : 0 ≤ i) :
    constantEndpoint n item true i = constantEndpoint n item false i := by
  simp [constantEndpoint,guard,h,Calls.position,Int.not_lt.mpr h]

end Production.Standard.General.Reference.Surface
