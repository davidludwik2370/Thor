import P3Requests
import P3Pilot

namespace Production.SyntaxTests
open PartC RequestTests
open ThorFrontDiscovery (Entry)
open ThorShipReads (run)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def here : Imports.Library := ⟨false,some "/rt",.package "/app" .entry⟩
def via : Physical.View := .imported "/rt" (some "/app")
def paths := [("thor","/mine"),("util","/lib"),("util","/old")]
def img : ThorFrontDiscovery.Image := ⟨[],[],paths,"linux","amd64",false⟩

example : Imports.collect [] paths = [("thor","/mine"),("util","/lib")] := by decide +kernel
example : Imports.resolve here paths "/app" "core:fmt" = some (.sdk "core" "fmt") := by decide +kernel
example : Imports.resolve here (("core","/special")::paths) "/app" "core:fmt" =
    some (.project (.package "/special/fmt" via)) := by decide +kernel
example : Imports.resolve here paths "/app" "thor:io" =
    some (.project (.package "/mine/io" via)) := by decide +kernel
example : Imports.resolve here paths "/rt/testing" "thor:io" =
    some (.project (.package "/rt/io" via)) := by decide +kernel
example : Imports.resolve here paths "/rt2/testing" "thor:io" =
    some (.project (.package "/mine/io" via)) := by decide +kernel
example : Imports.resolve {here with entry := .package "/rt/io" .entry} paths "/rt/testing" "thor:io" =
    some (.project (.package "/rt/io" (.imported "/rt" (some "/rt/io")))) := by decide +kernel
example : Imports.resolve here paths "/app" "unbound:fmt" = none := by decide +kernel

def unitFile (text : String) (name := "main.thor") : Entry := ⟨"/app",name,ThorFrontResolve.spelling text⟩
def imports := unitFile ("package main\nimport \"core:fmt\" / print, println\n" ++
  "main :: proc() {}\nimport \"util:p q\"\nimport * \"core:strings\"\nimport \"util:p q\"\n")
example : Imports.queue here img imports = some
    [.package "/lib/p q" via,.package "/lib/p q" via] := by decide +kernel

def excluded := unitFile "package main\nf :: proc(\n" "m_windows.thor"
def tagged := unitFile "#+ignore\npackage main\nf :: proc(\n"
def invalid := unitFile "package main\nf :: proc(\n"
def rowCounts (es : List Entry) :=
  (Syntax.trees img es).map fun ts => ts.map fun t =>
    (t.1.name,(ThorFrontResolve.rows t.2.input).length)

example : rowCounts [excluded,tagged] = some [] := by decide +kernel
example : rowCounts [excluded,invalid] = none := by decide +kernel
#guard rowCounts [unitFile Pilot.source "quad.thor"] == some [("quad.thor",43)]
#guard rowCounts [unitFile Pilot.forbidden "quad.thor"] == some [("quad.thor",46)]
#guard (rowCounts [unitFile (include_str "fixtures/unused_block.thor")]).isSome

-- Imports can recur through aliases of a directory. The second visit
-- must terminate, while an unanswered lookup must not classify a failure.
def redirected (dir : String) : ThorShipReads.World
  | .binding _ => some (.resolved dir)
  | .listing _ => some (.members ["main.thor","t_test.odin","t_test.thor"])
  | .file _ _ => some (.data [])
  | _ => none

def listed (path dir : String) (view := via) :=
  (run (redirected dir) (Physical.files (.package path view))).map (List.map Entry.name)
example : listed "/rt/../src" "/src" = some ["main.thor","t_test.odin","t_test.thor"] :=
  by decide +kernel
example : listed "/user/link" "/rt/pkg" = some ["main.thor"] := by decide +kernel
example : listed "/user/link" "/rt/packages" (.imported "/rt" (some "/rt/packages")) =
    some ["main.thor","t_test.odin","t_test.thor"] := by decide +kernel
example : listed "/rt/link" "/rt-new" = some ["main.thor","t_test.odin","t_test.thor"] :=
  by decide +kernel

def cyclic : ThorShipReads.World
  | .binding "/app" => some (.resolved "/app")
  | .binding "/app/sub" => some (.resolved "/app/sub")
  | .binding "/app/sub/.." => some (.resolved "/app")
  | .listing "/app" => some (.members ["main.thor","m_windows.thor"])
  | .listing "/app/sub" => some (.members ["other.thor"])
  | .file "/app" "main.thor" => some (.data (ThorFrontResolve.spelling "package main\nimport \"sub\"\n"))
  | .file "/app" "m_windows.thor" => some (.data excluded.raw)
  | .file "/app/sub" "other.thor" => some (.data (ThorFrontResolve.spelling "package sub\nimport \"..\"\n"))
  | _ => none

def names (w : ThorShipReads.World) (n : Nat) : Option (Option (List String)) :=
  (run w (Syntax.visit here img (Physical.initial here.entry) n)).map fun
    | .complete ts => some (ts.map fun (t : Entry × ThorFrontParse.Packet) => t.1.name)
    | _ => none

#guard names cyclic 3 == none
example : names cyclic 4 = some (some ["main.thor","other.thor"]) := by decide +kernel
#guard names (fun q => if q == .binding "/app/sub" then some .missing else cyclic q) 4 =
    some none
#guard names (fun q => if q == .binding "/app/sub" then none else cyclic q) 4 =
    none

end Production.SyntaxTests
