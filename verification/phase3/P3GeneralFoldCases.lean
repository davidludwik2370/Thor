import P3GeneralFoldResult
import P3GeneralSerialCases

namespace Production.Standard.General.Source.Sequence.Fold
open PartC Application Application.Callable
set_option autoImplicit false

open Staging.Publication Staging.Publication.Tests

-- A field deep in a resolved type determines how it crosses the boundary.
theorem nested (types : Layouts) :
    Shape types .result (.aggregate "struct"
      [("items",.fixed 3 (.slice (.native "int"))),("label",.native "string")]) .backing :=
  .aggregate (by simp) (.cons (a := .backing) (b := .literal)
    (.array (.slice (s := .fixed) (.scalar rfl))) (.cons (a := .literal) (.scalar rfl) .nil))

theorem unknownCapture :
    ¬Known ⟨host.shared,[some payloadBits],[none]⟩ :=
  missing (.inr (by simp))

theorem noHeaderOnly :
    ¬Known ⟨Literal.initial,[some image.value],[]⟩ := by
  intro ok
  obtain ⟨v,read,_⟩ := storage (vs := [image.value]) (cs := []) ok rfl rfl
    (p := [0,1]) (r := second) (.root (v := image.value) (off := 8) rfl rfl)
  contradiction

-- The outer reference is present, but its cell mentions a missing child.
theorem missingChild :
    ¬Known ⟨{Literal.initial with objects := [(first,image.value)]},
      [],[some (root first)]⟩ := by
  intro ok
  obtain ⟨v,read,_⟩ := storage (vs := []) (cs := [root first]) ok rfl rfl
    (p := [1,0,0]) (r := second) (.child (parent := first) (v := image.value) (off := 8)
      (.root (v := root first) (off := 0) rfl rfl) rfl rfl)
  contradiction

def reply : Host.End := ⟨[],.returned [image.value],host.shared⟩

theorem actual : ImageOf reply image := by
  refine ⟨rfl,⟨?_,?_⟩,captured,by decide,?_⟩
  · simp [Scope.bytes,image,root]
  · intro p a edge
    rcases paths edge with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
      exact ⟨payloadBits,rfl,by simp [Scope.bytes,payloadBits],by decide⟩
  · intro p a edge
    rcases paths edge with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

theorem backed :
    Deliver ⟨.forced false,false,("macos","aarch64")⟩ .backing reply empty Staging.Publication.Tests.result
      (.value restored) :=
  .owned (by decide) rfl (.inr rfl) actual Serial.Tests.delivered.2

theorem noStaticBacking {z entry after x} :
    ¬Deliver ⟨.forced true,false,("macos","aarch64")⟩ .backing z entry after (.constant x) := by
  intro impossible
  cases impossible with
  | constant _ port _ _ => contradiction

theorem barrier (target : String × String) (v : Value) :
    (Use.mk (.forced false) true target).inside ⟨.normal,false⟩ = true ∧
    (Use.mk (.automatic true) true target).inside ⟨.normal,false⟩ = false ∧
    exposed ⟨.normal,false⟩ true (some v) = none ∧
    exposed ⟨.override,false⟩ true (some v) = some v := ⟨rfl,rfl,rfl,rfl⟩

theorem dynamicResult (types : Layouts) :
    Shape types .result (.dynamic (.native "int")) .backing ∧
    portable false (atCall "odin" .backing) ∧
    ¬portable false (atCall "contextless" .backing) ∧
    ¬portable true (atCall "odin" .backing) :=
  ⟨.dynamic (s := .fixed) (.scalar rfl),rfl,by decide,by decide⟩

-- The direction is inherited by every field. An input may contain a
-- pure callback but neither a pointer nor an owned dynamic array.
theorem crossing (types : Layouts) :
    Shape types .input (.aggregate "struct"
      [("f",.callable true "odin" [] [.native "int"])]) .fixed ∧
    Shape types .result (.callable true "odin" [] [.native "int"]) .localOnly ∧
    Shape types .input (.callable false "odin" [] [.native "int"]) .localOnly ∧
    (∀ s, Shape types .input (.dynamic (.native "int")) s → s = .localOnly) ∧
    (∀ s, Shape types .input (.aggregate "struct"
      [("p",.fixed 2 (.pointer false (.native "int")))]) s → s = .localOnly) := by
  refine ⟨.aggregate (by simp) (.cons (a := .fixed) (b := .fixed) .callback .nil),
    .callback,.callback,?_,?_⟩
  · intro s seen
    cases seen
    rfl
  · intro s seen
    generalize htag : "struct" = tag at seen
    generalize hfs : [("p",Ground.fixed 2 (.pointer false (.native "int")))] = fs at seen
    cases seen with
    | boundedArray _ => contradiction
    | aggregate _ kids =>
      subst fs
      cases kids with
      | cons elem _ =>
        cases elem with
        | array ptr =>
          cases ptr
          rfl

-- The child returns backing, but the enclosing computation uses the
-- logical bytes, without exposing addresses from the caller's copy.
theorem nestedUse :
    Known (asInput ⟨.required,false⟩ false host.shared image.value) ∧
    ¬Known (asInput ⟨.required,false⟩ true host.shared image.value) := by
  have both (b : Bool) := parent backed (by decide) ⟨.required,false⟩ b
  obtain ⟨a,p,yes⟩ := both false
  obtain ⟨b,q,no⟩ := both true
  change Stop.returned [image.value] = .returned [a] at p
  change Stop.returned [image.value] = .returned [b] at q
  cases p
  cases q
  exact ⟨yes.mpr (.inl rfl),fun k => (by have bad := no.mp k; simp at bad)⟩

end Production.Standard.General.Source.Sequence.Fold


