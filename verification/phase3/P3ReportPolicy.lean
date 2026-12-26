import P3BackendNotes
import P3Argv

/- Presentation is a separate operation from analysis. Keep source
   diagnostics, the native transcript and the vet decision distinct.
   A memory verdict cannot change warning levels or recover a failed build. -/
namespace Production.Delivery.Child
open PartC Routing
open ThorShipCall (Call)
open Output (Json)
set_option autoImplicit false

structure Findings where
  errors : List Notice
  other : List Notice

namespace Report

inductive Mode where
  | summary | showAll | error
  deriving DecidableEq

def mode (cmd : Argv.Command) := cmd.options.foldl (fun prior opt =>
  if opt.operand.isSome then prior else
  match opt.head with
  | "--unverified" | "--unverified=show" => Mode.showAll
  | "--unverified=error" => .error
  | "--unverified=summary" => .summary
  | _ => prior) Mode.summary

structure Settings where
  flags : List String := []
  detail : Mode := .summary
  json : Bool := false
  collected : Bool := false
  deriving DecidableEq

def jsonOutput (cmd : Argv.Command) := cmd.options.foldl (fun prior opt =>
  match opt.head, opt.operand with
  | "-json-errors", none => true
  | "--diagnostic-format", some value => value == "json"
  | _, _ => prior) false

def settings (cmd : Argv.Command) (collecting : Bool) : Settings :=
  ⟨cmd.flags,mode cmd,jsonOutput cmd,collecting⟩

def Entry.unverified (e : Entry) :=
  e.stage == some "vet" && (e.certainty == some "unverified" ||
    e.code == some "thor/correction-unknown")

def hint (e : Entry) : String × String :=
  let m := (((e.messages.getD []).head?.join).getD "").toList
  if e.code == some "thor/cleanup-incomplete" then
    ("analysis-limit", "This location marks where checking stopped. No specific allocation was identified as leaking here.")
  else if e.code == some "thor/correction-unknown" then
    ("correction-validation", "Compiler validation of this suggested edit did not finish. Review it manually; no automatic correction is offered.")
  else if has m "budget" || has m "work limit" then
    ("analysis-limit", "The analyzer reached a work or depth limit. The remaining operations were not fully checked; this does not establish a memory bug.")
  else if has m "did not converge" then
    ("convergence-limit", "The analyzer could not establish a stable summary for this loop or recursive call. Review the ownership changes across iterations or calls.")
  else if has m "allocator lifetime is unknown" then
    ("allocator-ownership", "An enclosing arena or custom allocator may own this allocation. Check that allocator's cleanup and the caller's ownership contract before adding individual cleanup.")
  else if has m "size arithmetic" then
    ("size-arithmetic", "The allocation or buffer count may have wrapped or narrowed. Check that it still represents the intended size.")
  else if has m "layout" || has m "byte extent" then
    ("raw-memory-layout", "The analyzer cannot establish this access's size, layout or offset. Review the allocation extent, alignment and accessed range.")
  else if has m "no reviewed" || has m "opaque" || has m "callback" then
    ("call-contract", "The callee's reference effects are not fully known. Check whether it retains, releases or returns borrowed storage; a read-only input alone does not establish that contract.")
  else if has m "provenance" || has m "tracking depth" then
    ("reference-provenance", "The analyzer cannot identify all storage reached by this reference. Check its original owner and ensure that owner remains alive for every use.")
  else if has m "some paths" || has m "another path" || has m "may" then
    ("conditional-ownership", "The analyzer cannot resolve all ownership or cleanup paths here. Check that each allocation is released at most once and every reference is used before its storage is released.")
  else ("ownership-contract", "The available ownership information is insufficient to establish safety or a bug. Review the referenced storage's owner, cleanup and any escaping aliases.")

def prepare (choice : Mode) (e : Entry) : Entry :=
  let h := hint e
  let help := e.help.getD h.2
  let msgs := e.messages.map (fun xs =>
    if xs.contains (some help) then xs else xs ++ [some help])
  {e with
    level := some (if choice == .error then "error" else "info"),
    messages := msgs, reason := some h.1, help := some help, certainty := some "unverified",
    hasFix := false}

def strip (text : String) := (text.dropPrefix "Syntax Warning: ").toString

def normalize (e : Entry) : Entry :=
  {e with messages := e.messages.map (·.map (·.map strip))}

def present (s : Settings) (e : Entry) : Option Entry :=
  if e.unverified then
    if s.detail == .summary && !s.json && !s.collected then
      some (normalize {e with level := some "info"})
    else some (normalize (prepare s.detail e))
  else if e.level == some "warning" && s.flags.contains "-ignore-warnings" then none
  else if e.level == some "warning" && s.flags.contains "-warnings-as-errors" then
    some (normalize {e with level := some "error"})
  else some (normalize e)

abbrev Key := Option String × Option String × Option Nat × List String
def Entry.key (e : Entry) : Key := (e.level,e.atSite.file,e.atSite.offset,e.lines)

def first (seen : List Key) : List Entry → List Entry
  | [] => []
  | x::xs => if x.key ∈ seen then first seen xs else x :: first (x.key::seen) xs

def result (s : Settings) (xs : List Entry) := first [] (xs.filterMap (present s))

def findings (xs : List Entry) : Findings :=
  ⟨(xs.filter (·.level == some "error")).map Entry.notice,
   (xs.filter (·.level != some "error")).map Entry.notice⟩

-- These are observations of the source passes before translation, not
-- a request to choose which of the native errors survive.
structure Sources where
  policy : List Entry := []
  fnSafety : List Entry := []
  files : List (List Entry) := []

def Sources.entries (src : Sources) := src.policy ++ src.fnSafety ++ src.files.flatten

def invalid (flags : List String) (xs : List Entry) := xs.any fun e =>
  e.level == some "error" || (e.level == some "warning" && flags.contains "-warnings-as-errors")

def native (flags : List String) (xs : List Entry) : Findings :=
  findings (result {flags} xs)

end Report
end Production.Delivery.Child
