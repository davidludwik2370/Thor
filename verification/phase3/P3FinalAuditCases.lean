import P3FinalShipped
import P3Requests
import P3GeneralSourceCursorCases

-- B5. Two installations can agree on every executable byte while only
-- one can service an independent reading of standalone Odin.
namespace Production.Standard.Final.AuditCases
open PartC
set_option autoImplicit false
set_option maxHeartbeats 5000000

section
open General General.Source General.Source.Sequence.Fold
set_option maxRecDepth 32000
set_option maxHeartbeats 18000000
private def atFile (body : String) := do
  let u ← Raw.Tests.exampleOf body
  let (c,_) ← Diagnostics.preliminary u Packages.Tests.input
  return (c.rule,c.location,c.related)

#guard atFile "x::1\nx::2\nmain::proc(){}" ==
  some ("names-scope",("/p/s.thor",18,19),[("/p/s.thor",13,14)])
#guard (atFile "f::proc(#ro v:[]int){v[0]=1}\nmain::proc(){}").map Prod.fst == some "binding-slice"
#guard atFile "f::proc(#ro v:[]int){_=v[0]}\nmain::proc(){}" == none

-- A call that forwards a read-only argument must distinguish an actual
-- write by the callee from a read through exactly the same argument.
#guard atFile "put::proc(v:[]int){v[0]=1}\nf::proc(#ro x:[]int){put(x)}\nmain::proc(){}" ==
  some ("binding-slice",("/p/s.thor",65,66),[("/p/s.thor",52,53)])
#guard atFile "get::proc(v:[]int){_=v[0]}\nf::proc(#ro x:[]int){get(x)}\nmain::proc(){}" == none
#guard atFile "when true{a::1}\na::2\nmain::proc(){}" ==
  some ("names-scope",("/p/s.thor",29,30),[("/p/s.thor",23,24)])
#guard atFile "when false{a::1}\na::2\nmain::proc(){}" == none
#guard atFile "_::1\n_::2\nmain::proc(){}" == none

private def file (path : String) (v : Names.Visibility) (p : Catalog.Path := []) : Catalog.File :=
  ⟨path,[⟨p,⟨"x",(path,0,1),v,[]⟩⟩],[]⟩
private def dup (fs : List Catalog.File) (choice : Option Bool := none) :=
  (Diagnostics.duplicateIn (fun _ => choice) ⟨"/p","p",("a",0,1),fs⟩).isSome
private def first := file "a" .external
private def guarded := file "b" .packageOnly [([(("b",2,3),[])],true)]
#guard !dup [first,first]
#guard !dup [first,file "b" .fileOnly]
#guard !dup [file "a" .fileOnly,file "b" .fileOnly]
#guard dup [first,file "b" .external]
#guard !dup [first,guarded]
#guard !dup [first,guarded] (some false)
#guard dup [first,guarded] (some true)
end

private def tool := "/env/odin"
private def ready : Platform := {RequestTests.host with tools := [(tool,[42])]}
private def withBackend (root : Option ThorShipReads.Value) : Platform :=
  {ready with resources := fun
    | .tool "thor/backend-runtime" => root
    | q => ready.resources q}
private def missing := withBackend none
private def starved : Platform := {ready with budget := fun _ => 0}
private def inventory (p : Platform) :=
  let k := Provision.kit p
  (k.host,k.environment,k.tools,k.sdk)
private def service (p : Platform) :=
  (resources p tool).map fun r => (r.backend,r.runtime,r.sdk,r.budget 7)
private def direct (p : Platform) :=
  ThorShipReads.run (fun _ => some (.data []))
    (Odin.direct .collections p (.directory "/p") ⟨"/p",tool,"transpile",[],[]⟩)

#guard inventory ready == inventory missing
#guard inventory ready == inventory starved
#guard Provision.binary missing tool == some [42]
#guard service ready == some ("/built/lib", some "/src/runtime",some "/env",7)
#guard service missing == none
#guard service (withBackend (some .missing)) == none
#guard service (withBackend (some (.resolved ""))) == none
#guard service starved != service ready
#guard service {ready with external := fun _ => [43]} == service ready
#guard direct ready == some (tool,["check","/p","-collection:__thor_project=/p",
    "-collection:__thor_runtime=/built/lib"],[])
#guard (direct missing).isNone

-- A library request still owes translation. It cannot use the delivery
-- postcondition for a process or manufacture a startup call.
private def buildWith (flags : List String) : Argv.Command := ⟨.build,".",[],flags,[]⟩
#guard Client.ordinary (buildWith [])
#guard !Client.ordinary (buildWith ["-no-entry-point"])
#guard !Client.ordinary (buildWith ["-build-mode:static"])
#guard Final.Entry.library (buildWith ["-no-entry-point"])
#guard Final.Entry.library (buildWith ["-build-mode:static"])
#guard !Final.Entry.library (buildWith ["-build-mode:static","-build-mode:exe"])

-- Field names alone would survive inserting a parse, successful build
-- or another precondition. Check the specialized types under a *local*
-- variable. Nothing here is an inhabitant of Shipped.
section
variable (i : Installation) (h : Shipped i)
private abbrev toolsAt := (reviewedStation i).tools
private noncomputable abbrev specAt := book (sourceFor i) (toolsAt i).equipment
#guard_msgs(drop info) in
#check (h.coverage.read : ∀ p x input, Scope.Entry (toolsAt i).equipment p x input →
  ∃ r, sourceFor i p x input r)
#guard_msgs(drop info) in
#check (h.commands.valid : ∀ (a : Attempt) x opts b, Schedule.Fair a.choices →
  (specAt i) a.platform x = some (opts,.valid b) → Output (toolsAt i) a x opts b)
#guard_msgs(drop info) in
#check (h.commands.invalid : ∀ (a : Attempt) x opts c cs, Schedule.Fair a.choices →
  (specAt i) a.platform x = some (opts,.invalid c cs) → Refusal (toolsAt i) a x opts c cs)
#guard_msgs(drop info) in
#check (h.commands.build : ∀ (a : Attempt) x opts b c, Schedule.Fair a.choices →
  (specAt i) a.platform x = some (opts,.valid b) → Client.Request x c .build →
  Delivered (toolsAt i) a x b (Build (toolsAt i) a x b c opts.tool))
#guard_msgs(drop info) in
#check (h.commands.run : ∀ (a : Attempt) x opts b c, Schedule.Fair a.choices →
  (specAt i) a.platform x = some (opts,.valid b) → Client.Request x c .run →
  Delivered (toolsAt i) a x b (Run (toolsAt i) a x b c opts.tool))
#guard_msgs(drop info) in
#check (h.commands.vet : ∀ (a : Attempt) x opts b c, Schedule.Fair a.choices →
  (specAt i) a.platform x = some (opts,.valid b) → Client.Request x c .vet →
  Delivered (toolsAt i) a x b (fun _ => Client.Vetted b.memory c))
#guard_msgs(drop info) in
#check (h.commands.rejected : ∀ (a : Attempt) x opts d ds c act, Schedule.Fair a.choices →
  (specAt i) a.platform x = some (opts,.invalid d ds) → act ∈ [.build,.run,.vet] →
  Client.Request x c act → Rejected (toolsAt i) a x)
#guard_msgs(drop info) in
#check (h.commands.edits : ∀ (a : Attempt) x c opts d r log n, Schedule.Fair a.choices →
  (specAt i) a.platform x = some (opts,d) → Argv.parse x.argv = some c →
  Client.Exit (toolsAt i).processor a x r log n → Editing.Policy (specAt i) (toolsAt i) a x c opts d r log n)
end

end Production.Standard.Final.AuditCases
