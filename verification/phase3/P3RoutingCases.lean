import P3RoutingProofs
import P3Requests

namespace Production.Delivery.Routing.Tests
open PartC RequestTests
open ThorShipCall (Call)
set_option autoImplicit false

def attempt : Attempt := ⟨host,[],fun _ => [],fun _ => 0⟩
def custom : NativeOptions := ⟨["-debug"],[("INPUT","path with =")],"/output/a b",false⟩
def api (n := custom) : Adapter := ⟨fun _ _ => n,fun _ _ _ _ => ⟨.accepted,[]⟩⟩
def image (action : String) (input : List String := []) (kind := "package") : Bundle :=
  let opts : Options := ⟨"/src","/tool path/odin",action,input,[("lib","-file")]⟩
  ⟨[("/out dir/main.odin",[7])],[kind,"/out dir"] ++ opts.encode,[],[],[]⟩
def launch (b : Bundle) (n := custom) : Option Call := do
  let (r,o) ← prepare (api n) host b
  ThorShipCall.call r o

def command (verb : String) (args : List String) : Call :=
  ("/tool path/odin",verb::"/out dir"::args,[("INPUT","path with =")])
def building := command "build" ["-debug","-json-errors","-out:/output/a b","-max-error-count:10000"]
def checking := command "check" ["-debug","-json-errors","-max-error-count:10000"]

example : launch (image "build") = some building := by
  simp only [launch,prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
  decide +kernel
example : launch (image "run") = some building := by
  simp only [launch,prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
  decide +kernel
example : launch (image "vet") = some checking := by
  simp only [launch,prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
  decide +kernel
example : launch (image "vet" ["-build-mode:test"])
    {custom with flags := ["-build-mode:test"]} =
    some (command "build" ["-build-mode:test","-json-errors","-out:/output/a b","-max-error-count:10000"]) :=
  by
    simp only [launch,prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
    decide +kernel
example : launch (image "run" [] "file") =
    some (command "build" ["-file","-debug","-json-errors","-out:/output/a b","-max-error-count:10000"]) :=
  by
    simp only [launch,prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
    decide +kernel
example : launch (image "build") {custom with raw := true} =
    some (command "build" ["-debug","-out:/output/a b"]) := by
  simp only [launch,prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
  decide +kernel
example : launch (image "build") {custom with flags := ["-out:x=y"]} =
    some (command "build" ["-out:x=y","-json-errors","-max-error-count:10000"]) := by
  simp only [launch,prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
  decide +kernel
example : prepare (api {custom with raw := true}) host (image "vet") = none := by
  simp only [prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
  decide +kernel
example : prepare (api {custom with flags := ["-file"]}) host (image "build") = none := by
  simp only [prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
  decide +kernel
example : prepare (api custom) host (image "run" [] "other") = none := by
  simp only [prepare,parse,image,Start.decode,List.cons_append,List.nil_append]
  decide +kernel
example : prepare (api custom) host (image "not-a-command") = none := by
  simp only [prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
  decide +kernel
example : prepare (api custom) host {(image "run") with flags :=
    ["file","m.odin","src","odin","build","0","-debug"]} = none := by
  have h : Options.decode ["src","odin","build","0","-debug"] = none := by
    cases e : Options.decode ["src","odin","build","0","-debug"] with
    | none => rfl
    | some val => exact False.elim (Options.noOrphan "-debug" val e)
  simp [prepare,parse,Start.decode,h]

-- A malformed request cannot elicit a spurious success, even if every
-- reply of the adapter would be an acceptance.
example : execute (sender (backend (api custom))) attempt (image "unknown") = .failed malformed :=
  invalid (by simp only [attempt,prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]; decide +kernel)
example : execute (sender (backend (api custom))) attempt (image "transpile") =
    .done (finish (image "transpile") none []) :=
  reached (.halt (by simp only [sender,start,backend,prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact];rfl))

def once : Adapter :=
  {api custom with observe := fun _ n _ _ => if n == 0 then ⟨.collision,[]⟩ else ⟨.accepted,[]⟩}
def after := ThorShipCall.retry building
def job : Job := ⟨false,0,building,image "run",[]⟩
def again := job.again after (image "run")

theorem rerun : execute (sender (backend once)) attempt (image "run") =
    .done (finish (image "run") (some after)
      [(building,(image "run").files),(after,(image "run").files)]) := by
  apply reached
  refine .next (t := Cursor.command job) ?_
    (.next (t := Cursor.retrying job .collision) ?_
    (.next (t := Cursor.command again) rfl
    (.next (t := Cursor.retrying again .accepted) ?_ (.halt rfl))))
  · let r := (backend once).request host (image "run")
    have made : ThorShipCall.call r.1 r.2 = some building := by
      simp only [r,backend,prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
      decide +kernel
    have mapped : r.2.raw = false := by
      simp only [r,backend,prepare,parse,image,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
      decide +kernel
    change start (backend once) attempt (image "run") = _
    unfold start
    dsimp only
    change (match ThorShipCall.call r.1 r.2 with
      | none => _
      | some c => Move.next (Cursor.command ⟨r.2.raw,0,c,image "run",[]⟩)) = _
    rw [made,mapped]
    rfl
  all_goals simp only [sender,backend,response,job,again,Job.again,prepare,parse,image,
    Start.decode,List.cons_append,List.nil_append,Options.decodeExact] <;> rfl

example : Launch.entry after = some (.directory "/out dir") := by decide +kernel

end Production.Delivery.Routing.Tests
