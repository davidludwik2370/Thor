import P3Nodes

/- The library interface is part of the source language. A qualified
   spelling does not imply the corresponding operation. Installation,
   file-local visibility and lexical binding must all agree. -/
namespace Production.Standard.Library
open PartC Calls
set_option autoImplicit false

inductive Package where
  | basic
  | format
  deriving DecidableEq

def Package.key : Package → String
  | .basic => "basic"
  | .format => "format"

-- Reserve the entire basic wildcard surface, including names whose
-- operations are still outside the expression reader. A failed selection
-- must not silently fall back to some other member.
def Package.members : Package → List String
  | .basic => [
      "pmap","hash","try_hash","Hash_Algorithm","Hash_Error","deepclone","deepfree",
      "Deep_Error","to_set","to_slice","zip","print","type","size","swap","scoped_arena",
      "sorted","_int","_i64","_uint","_u64","_i128","_f32","_f64","_bool","_string",
      "_i32","_i16","_i8","_u32","_u16","_u8","input","read","write",
      "clone","fmap","split","join","filter","and","or","sum","range_end",
      "range_start_end","range_start_end_step","range","chr","ord_string",
      "ord_rune","ord_bytes","ord","random","table"]
  | .format => ["format","format_options","format_plain","group_integer"]

structure Opening where
  lib : Package
  atImport : Site
  qualifier : Option String
  selected : List String

def opening (lib : Package) (site : Site) (alias : Option String)
    (picks : List String) : Option Opening := do
  guard ((alias != some "*" || (picks.isEmpty && lib == .basic)) &&
    (alias != some "_" || !picks.isEmpty))
  guard (picks.Nodup && picks.all lib.members.contains)
  let qualifier := match alias with
    | some "_" => none
    | some "*" | none => some lib.key
    | some a => some a
  return ⟨lib,site,qualifier,if alias == some "*" then lib.members else picks⟩

abbrev Scope := List Opening

def reserved (xs : Scope) : List String :=
  xs.filterMap Opening.qualifier ++ xs.flatMap Opening.selected

def distinct (xs : Scope) (other : List String) : Bool :=
  decide ((xs.map Opening.lib).Nodup ∧ (xs.filterMap Opening.qualifier).Nodup ∧
    (xs.flatMap Opening.selected).Nodup) &&
  (reserved xs).all (!other.contains ·)

def provides (xs : Scope) (lib : Package) (qualifier : Option String) (member : String) : Bool :=
  lib.members.contains member && xs.any fun o =>
    o.lib == lib && match qualifier with
      | none => o.selected.contains member
      | some _ => o.qualifier == qualifier

theorem provenance {xs : Scope} {lib q name} :
    provides xs lib q name = true ↔ name ∈ lib.members ∧ ∃ o ∈ xs,
      o.lib = lib ∧ (match q with
        | none => name ∈ o.selected
        | some _ => o.qualifier = q) := by
  cases q <;> simp [provides]

theorem selected {lib site alias picks o} (ok : opening lib site alias picks = some o)
    {name} (pick : name ∈ picks) : provides [o] lib none name = true := by
  simp [opening,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨mode,_⟩,⟨_,known⟩,rfl⟩ := ok
  have ne : alias ≠ some "*" := by
    intro eq
    subst alias
    simp at mode
    simp [mode.1] at pick
  simp [provides,known _ pick,ne,pick]

theorem star (site) (name) (ok : name ∈ Package.basic.members) :
    ∃ o, opening .basic site (some "*") [] = some o ∧
      provides [o] .basic none name ∧ provides [o] .basic (some "basic") name := by
  simp [opening,guard,provides,ok,Package.key]

end Production.Standard.Library
