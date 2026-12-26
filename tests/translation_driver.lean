import ThorJoinBoundary
import ThorJoinCompanions
open ThorJoinEntry ThorJoinPlan ThorJoinDriver ThorJoinRetry
open ThorScalarDelivery (History)
open ThorJoinPilot (encode file plain)
open ThorPrintSyntax (bytes)

private def ensure (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

private def checkRoute (a : ThorShipPlan.Action) : IO Unit := do
  let cmd := ThorShipPlan.name a
  for f in values do
    for operand in ["-help","--version","--odin=else","--fn-safety","other.thor","π a"] do
      for args in [[f,operand,"main.thor"],[f ++ "=" ++ operand,"main.thor"]] do
        let full := args ++ ["--","--version","--help","--odin=child"]
        ensure (source full == "main.thor") s!"source {cmd} {f} {operand}"
        ensure (classify cmd full [] false true == .translate (route a)) "operand leaked"
  for flag in queryFlags do
    ensure (classify cmd [] [flag] false true == .listing) "unhandled query"
    ensure (classify cmd [] [flag] false false == .invalid) "query before validation"
  let req : ThorShipInput.Request := ⟨a,("arm64","darwin"),[],[],[]⟩
  let opts : ThorShipCall.Options := ⟨"odin","lib p",true,[],[],"out",false⟩
  let gen := {opts with target := "ordinary"}
  let pkg := {opts with target := "archive"}
  let run := fun (probe : Choice _ String) (status : Int) =>
    drive req false false probe (.ok gen) (.ok pkg) (fun _ => .ok status)
  for probe in [.failed "writer", .declined, .accepted opts] do
    for code in [0,1,137] do
      match run probe code with
      | .error e => ensure (a == .build && probe == .failed "writer" && e == "writer") cmd
      | .ok (.files _) => ensure (a == .transpile) cmd
      | .ok (.policy status) =>
        ensure (code != 0 && status == code && a != .transpile &&
          !(a == .build && probe == .failed "writer")) cmd
      | .ok (.invoke act c) =>
        let path := if a == .publish then "archive"
          else if a == .build && probe == .accepted opts then "lib p" else "ordinary"
        ensure (code == 0 && a == act && a != .transpile &&
          !(a == .build && probe == .failed "writer") && c.2.1[1]? == some path &&
          c.2.1.head? == ThorShipPlan.native (a == .test) a && c.2.1[2]? == some "-file") cmd
      | _ => throw (IO.userError cmd)

#eval show IO Unit from do
  for a in actions do checkRoute a
  for c in ["report","root","new","migrate","bundle","verify-translation","version","__symbolize"] do
    ensure (classify c [] [] false true == .admin) c
  ensure (classify "ast" [] [] false true == .translate .ast) "AST"
  ensure (classify "build" ["--version"] [] false true == .information) "version"
  ensure (classify "bogus" [] [] false true == .usage) "unknown"
  let c : ThorShipCall.Call := ("odin",["build","lib p","-file","-use-separate-modules"],[("A","1")])
  let again := ThorShipCall.retry c
  ensure (again == ("odin",["build","lib p","-file","-use-single-module"],[("A","1")])) "retry"
  for strict in [true,false] do
    for fatal in [true,false] do
      for reason in [Response.overflow,.timeout,.success,.failed,.cancelled] do
        ensure (ThorJoinRetry.next c strict fatal reason == .stop) "terminal"
      ensure (ThorJoinRetry.next c strict fatal .collision == .modules) "collision"
      ensure (ThorJoinRetry.next again strict fatal .collision == .stop) "second collision"
      ensure (ThorJoinRetry.next c strict fatal .unused ==
        if strict || fatal then .stop else .rewrite) "warning policy"
  let src := bytes "package main\nquad :: fn(x: int) -> int {\n    result :> 4 * x\n    result\n}\nmain :: proc() {}\n"
  let out := bytes "package main\nquad :: proc(x: int) -> int {\n    result := 4 * x\n    return result\n}\nmain :: proc() {}\n"
  let hist : History := ⟨fun _ => some [0], [0,1,0], [[88]]⟩
  let d : ThorIndexPublish.Disk := ⟨fun _ => some [65],fun _ => true⟩
  let o : ThorShipCall.Options := ⟨"odin","p/a.odin",false,[],[],"bin",false⟩
  let world : ThorShipReads.World := fun
    | .binding "base" => some (.resolved "dir")
    | .file "dir" "a.thor" => some (.data src)
    | .file "dir" "other" => some (.data [10])
    | _ => some .missing
  let call := fun n => file world "base" n d o (fun _ s => some s) (plain hist 0)
  ensure ((call "a.thor").map encode == some out) "ordinary readback"
  ensure (call "other" == some [10]) "fallback changed bytes"
  ensure (call "missing" == none) "missing source"
  for args in [["check","p/a.odin","-file"],["build","p/a.odin"],["build","-file","p/a.odin"]] do
    ensure (ThorJoinPilot.openTarget d (some ("odin",args,[])) == none) "malformed handoff"
  IO.println "checked"

open ThorJoinCompanions (Context stamp replay)
#eval show IO Unit from do
  -- An empty control projection still has an exact identity. Neither
  -- changing inputs nor swapping in another reader can reuse the stamp.
  let src : ThorFrontDiscovery.Image :=
    {disk := [⟨"dir","f.thor",[97]⟩], system := "darwin", arch := "arm64"}
  let dst := {src with disk := [⟨"dir","f.odin",[98]⟩]}
  let req : ThorShipInput.Request := ⟨.transpile,("darwin","arm64"),[],[],[]⟩
  let ctx : Context := (req,("v1","normal","checked"),[("runtime",[99])])
  let id := stamp ctx src dst
  let ok := replay (fun _ _ _ => some [])
  ensure (ok ctx src dst id [] |>.isSome) "valid replay"
  ensure (replay (fun _ _ _ => none) ctx src dst id [] |>.isNone) "unreadable output"
  for alt in [{src with system := "other"},{src with testing := true},
      {src with overlay := src.disk},{src with arch := "amd64"},
      {src with collections := [("dep","elsewhere")]},
      {src with disk := [⟨"dir","f.thor",[98]⟩]}] do
    ensure (ok ctx alt dst id [] |>.isNone) "stale source"
  for other in [(req,("v1","override","checked"),ctx.2.2),
                (req,("v1","normal","unchecked"),ctx.2.2),
                (req,("v2","normal","checked"),ctx.2.2),
                (req,ctx.2.1,[("runtime",[98])]),
                ({req with action := .build},ctx.2)] do
    ensure (ok other src dst id [] |>.isNone) "stale context"
  for alt in [src,{dst with disk := []},{dst with disk := dst.disk ++ dst.disk},
              {dst with disk := [⟨"dir","f.odin",[99]⟩]}] do
    ensure (ok ctx src alt id [] |>.isNone) "stale target"
