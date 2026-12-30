import VtGuarantee
import P3PackageTests
import VtCases

namespace Practical.Verdicts.InputChecks
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Cases General General.Source General.Source.Sequence.Fold
open RequestTests (host)
open ThorFrontResolve (spelling)
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def basic : Argv.Command := ⟨.vet,".",[],[],[]⟩
def cmd (flags : List String) := {basic with flags}
def simple := "package main\nmain :: proc() {}\n"
def conditional := "package main\nwhen FLAG { value :: 1 } else { value :: 2 }\nmain :: proc() {}\n"
def src (text : String := simple) (answer : Option Bool := none) (c := basic)
    (other := "") : Option Startup.Project := do
  let files : List ThorFrontDiscovery.Entry :=
    [⟨"/p","main.thor",spelling text⟩] ++
      (if other.isEmpty then [] else [⟨"/p","extra.thor",spelling other⟩])
  let i := {Packages.Tests.input with command := c, entries := files}
  let img ← Raw.config host i
  let fs ← Raw.parse {img with disk := files} files
  let u : Raw.Universe := ⟨fs,← Raw.catalog Packages.Tests.w (Packages.context host i) fs,[],[]⟩
  return {input := ⟨i,u,fun _ => answer,host.host⟩}

def key (p : Option Startup.Project) := p.bind Startup.selected
def ok := src simple
def alpha := src conditional (some true)
def beta := src conditional (some false)
-- resolved
#guard (key ok).isSome && (key ok).any (fun k => k.pages.length == 1 && k.globals == [k.main.1])
-- selection
#guard key (src simple none basic "#+ignore\npackage main\nmain :: proc(\n") == key ok &&
  (key (src simple none basic "package main\nextra :: 8\n")).any (fun k =>
    k.pages.length == 2 && k.globals.length == 2)
-- duplicate
#guard (key (src simple none basic simple)).isNone &&
  (key (src "package main\nother :: proc() {}\n")).isNone
-- signature
#guard (key (src "package main\nmain :: proc(x: int) {}\n")).isNone &&
  (key (src "package main\nmain :: proc() -> int { return 3 }\n")).isNone
-- undecided
#guard (src conditional).isSome && (key (src conditional)).isNone &&
  (key alpha).isSome && (key beta).isSome && key alpha != key beta
def guardedImport := "package main\nwhen FLAG { import \"core:fmt\" }\nmain :: proc() {}\n"
-- providerSwitch
#guard let selected := src guardedImport (some true)
       let disabled := src guardedImport (some false)
       (key selected).any fun a => (key disabled).any fun b =>
         a.pages == b.pages && a.globals == b.globals && a.imports.length == 1 &&
         b.imports.isEmpty && a != b && (key (src guardedImport)).isNone &&
         disabled.any (fun p => !Startup.early p ⟨some a,none⟩)
-- currentActivity
#guard beta.any (fun p =>
  Startup.ready p ⟨key beta,none⟩ && !Startup.ready p ⟨key alpha,none⟩)
-- staleFlags
#guard (src simple none (cmd ["-disable-assert"])).any (fun p =>
  (Startup.selected p).isSome && !Startup.early p ⟨key ok,none⟩)
-- staleText
#guard (src (simple ++ "// changed\n")).any (fun p =>
  (Startup.selected p).isSome && !Startup.early p ⟨key ok,none⟩)
-- sameSelection
#guard key (src simple none {basic with action := .run,arguments := ["one"]}) == key ok &&
  key (src simple none {basic with action := .build}) == key ok &&
  key (src simple none {basic with options := [⟨"--unverified",none⟩]}) == key ok

def lib : Startup.Runtime := [("dep.odin",[7])]
def sdk (p : Startup.Project) := {p with runtime := lib}
def recognized (p : Startup.Project) := Startup.Audit.mk (Startup.selected p) (some lib)
-- missingReview
#guard ok.any (fun p => Startup.ready (sdk p) (recognized p) &&
  !Startup.ready (sdk p) ⟨Startup.selected p,none⟩ &&
  !Startup.ready (sdk p) ⟨Startup.selected p,some [("dep.odin",[8])]⟩ &&
  !Startup.ready {p with runtime := lib ++ lib} ⟨Startup.selected p,some (lib ++ lib)⟩ &&
  !Startup.ready {(sdk p) with customTarget := true} (recognized p))
-- unsupported
#guard (src simple none (cmd ["-define:FLAG=true"])).any (fun p =>
  !Startup.late (sdk p) (recognized p)) &&
  (src simple none (cmd ["-disable-assert"])).any (fun p =>
    !Startup.late (sdk p) (recognized p))

end Practical.Verdicts.InputChecks
