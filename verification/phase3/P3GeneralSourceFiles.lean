import P3PackageSyntax

/- Filename selection precedes the header decision. Only an active
   file contributes declarations. Offset-based masking preserves the
   source sites used by captures and diagnostics. -/
namespace Production.Standard.General.Reference.Surface.Selection
open PartC
open ThorInput (Bytes word)
open ThorFrontDiscovery (Entry)
open ThorC1ScanBoundary.Prologue (collectTags fold)
set_option autoImplicit false

structure Unit where
  original : Entry
  offset : Nat
  noAlloc : Option Site

def Unit.body (u : Unit) : Bytes :=
  (u.original.raw.take u.offset).map (fun b => if b == 10 then 10 else 32) ++
    u.original.raw.drop u.offset

theorem sameExtent (u : Unit) : u.body.length = u.original.raw.length := by
  simp only [Unit.body,List.length_append,List.length_map,List.length_take,List.length_drop]
  omega

theorem sameSuffix (u : Unit) : u.body.drop u.offset = u.original.raw.drop u.offset := by
  by_cases le : u.offset ≤ u.original.raw.length
  · unfold Unit.body
    rw [List.drop_append_of_le_length]
    · simp
    · simp [le]
  · rw [List.drop_eq_nil_of_le (by rw [sameExtent]; omega),
      List.drop_eq_nil_of_le (by omega)]

def target (system arch : String) : ThorPackage.Config :=
  ⟨[],[],word (if system == "macos" then "darwin" else system),
    word (if arch == "aarch64" then "arm64" else arch)⟩

def eligible (cfg : ThorPackage.Config) (directory : Bool) (e : Entry) :=
  !directory || listedName cfg e

-- Keep the actual origin of a file policy. A different option, an
-- unknown policy or a malformed directive cannot be silently discarded.
def vetAllocation (t : ThorInput.Token) : Bool :=
  let name := word "#+vet"
  let blanks := fun b => b == 32 || b == 9 || b == 13
  let tail := t.text.drop name.length
  name.isPrefixOf t.text && tail.head?.any blanks &&
    (tail.dropWhile blanks).reverse.dropWhile blanks == (word "no_alloc").reverse

def document (cfg : ThorPackage.Config) (directory : Bool) (e : Entry) :
    Option (Option Unit) := do
  guard (e.name.length > 5 && e.name.endsWith ".thor")
  let base := (e.name.dropEnd 5).toString
  guard (base.toList.all fun c => c.isAlphanum || c == '_' || c == '-' || c == '.')
  unless eligible cfg directory e do return none
  let i := ThorFrontLex.bomWidth e.raw
  let events ← collectTags (true,true) (e.raw.length + 1) (e.raw.drop i) i
  let tags ← fold cfg false events.packageAt events.tags
  unless tags.active do return none
  let vet := events.tags.filter vetAllocation
  guard (vet.length ≤ 1 && events.tags.all fun t => (word "#+build ").isPrefixOf t.text ||
    (word "#+build\t").isPrefixOf t.text || vetAllocation t)
  let policy := vet.head?.map fun t => (Origins.key e.dir e.name,t.pos,t.pos + t.text.length)
  return some ⟨e,events.packageAt,policy⟩

def sources (p : Platform) (input : Origins.Prepared) : Option (List Unit) := do
  let cfg := target p.host.1 p.host.2
  let directory := match input.root with | .single .. => false | .package .. => true
  guard (input.command.flagsForSelection.isEmpty && input.command.action != .test)
  guard (input.entries.map (·.name)).Nodup
  let files ← input.entries.mapM (document cfg directory)
  let active := files.filterMap id
  guard (!active.isEmpty)
  return active

theorem bypass {cfg} {e : Entry}
    (thor : e.name.endsWith ".thor") (long : e.name.length > 5)
    (spelling : (e.name.dropEnd 5).toString.toList.all
      (fun c => c.isAlphanum || c == '_' || c == '-' || c == '.'))
    (off : listedName cfg e = false) :
    document cfg true e = some none := by
  simp only [document,eligible,off,thor,long,spelling]
  simp [guard]

end Production.Standard.General.Reference.Surface.Selection
