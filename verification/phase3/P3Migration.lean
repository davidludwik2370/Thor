import P3PackageLink
import ThorGrammarProject

/- Native indexing is a property of an occurrence, not the caller or
   specialization cache. The existing independent grammar definition
   consumes the same post-identifier byte suffix. -/
namespace Production.Standard.Packages.Migration
open PartC Calls
set_option autoImplicit false

theorem marker (raw : ThorInput.Bytes) (offset : Nat) :
    marked raw offset = ThorGrammarProject.usesMarker (raw.drop offset) := by
  have tag : ThorFrontResolve.spelling "/*odin-bounds*/" = ThorInput.word "/*odin-bounds*/" :=
    by decide +kernel
  simp only [marked,ThorGrammarProject.usesMarker,tag]

theorem agreed {args : List Int} (ok : ∀ i ∈ args, 0 ≤ i) (w form) :
    checkedWindow true w form args = checkedWindow false w form args := by
  have none : args.any (· < 0) = false := by
    simp only [List.any_eq_false,decide_eq_true_eq,Int.not_lt]
    exact ok
  simp [checkedWindow,none]

theorem template {types contracts decl key r}
    (ok : recipe types contracts decl = some (key,r)) :
    r.catalogue.odinBounds = decl.file.odinBounds := by
  unfold recipe at ok
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  rfl

theorem binding (r : Recipe) (vars : Types) :
    ({r.catalogue with names := vars ++ r.catalogue.names} : Catalogue).odinBounds =
      r.catalogue.odinBounds := rfl

theorem subscript {c : Check} {xs : List Node} {i} {p : Site} {base : List Step}
    (indexed : argumentIndex (expr c i) xs = some base)
    (one : split ":" xs = [xs]) (prefixCode : List Step) :
    Calls.selection (expr c i) p prefixCode xs c =
      some ⟨some .int,prefixCode ++ base ++ [.pick p .item (c.indexPolicy p xs),.load p],false⟩ :=
  by simp [Calls.selection,itemPlace,ItemPlace.value,ItemPlace.capture,one,indexed,
    List.append_assoc]

end Production.Standard.Packages.Migration
