import ThorHandoffFiles

open ThorScalar ThorSharedRoute ThorHandoffPrefix ThorHandoffNative ThorHandoffAgreement
set_option maxRecDepth 64000
set_option maxHeartbeats 50000000

-- The native gate cannot assume the intended translation, successful
-- parsing, the freshness of a digest or a successful command.
example {lib f w d} (ok : admissible lib f) (size : (text .thor lib f).length ≤ 65536)
    (files : present w (text .thor lib f)) (managed : ThorIndexPublish.Tracked scope d)
    (digest es slot actual result) :
    submit lib digest (text .thor lib f) false actual = some result ↔
      actual = result ∧ delivered lib digest (text .thor lib f) w d es slot result :=
  production ok size files managed digest es slot actual result

def sample : Bytes := [0,1,35,69,171,255]
def stem := "__thor_00012345abff_"
#guard seed sample == ascii "00012345abff"
#guard salt sample (ascii (stem ++ "x_x_suffix")) == ascii "00012345abff_x_x_x"
#guard salt sample (ascii ("prefix" ++ stem)) == ascii "00012345abff_x"
#guard salt sample (ascii "__thor_00012345abff") == seed sample
#guard ThorSharedOutput.validSalt (ascii "00012345abff_x_x")
#guard ["01234","00012345abFF","00012345abff_","00012345abffx_","00012345abff_x_y",
        "00012345abff__","00012345abff!"].all fun s => !ThorSharedOutput.validSalt (ascii s)
#guard mode ["-no-entry-point"] == none
#guard mode ["-build-mode:obj","-no-entry-point"] == none
#guard mode ["-build-mode:obj","-use-single-module","-no-entry-point"] == none

def attempted (lib : Bool) := Id.run do
  let f := ThorSharedPilot.exampleFile lib
  let s := text .thor lib f
  let target := ThorSharedOutput.full (salt sample s) lib f
  let a := candidate lib s target
  let verify := submit lib sample s false
  let yes := fun v => decide (verify v = some v)
  let no := fun v => (verify v).isNone
  let wrong := fun bytes => candidate lib s bytes
  let call := fun program args env => {a with call := (program,args,env)}
  let args := a.call.2.1
  let retry := fun extra => (submit lib sample s true (recover a extra)).isSome
  return yes a &&
    [wrong [],wrong target.tail,wrong (target ++ [10]),wrong (target.dropLast ++ [32]),
     wrong (ThorSharedOutput.full (ascii "00012345abff_x") lib f),wrong (text .odin lib f),
     {a with inputs := []}, {a with inputs := [("pilot.thor",s ++ [10])]},
     {a with inputs := [("elsewhere.thor",s)]}, {a with inputs := a.inputs ++ a.inputs},
     {a with outputs := []}, {a with outputs := a.outputs ++ a.outputs},
     {a with outputs := [("other.odin",target)]},
     call "other" args [],call "odin" args.reverse [],call "odin" args.dropLast [],
     call "odin" args [("changed","value")],recover a ["-thread-count:1"],
     recover a ["-use-single-module"],recover a ["-file"]].all no &&
    retry ["-thread-count:1"] && retry ["-use-single-module"] &&
    retry ["-thread-count:1","-use-single-module"] &&
    retry ["-use-single-module","-thread-count:1"] &&
    !(retry ["-file"]) && !(retry ["-thread-count:1","-thread-count:1"]) &&
    !(retry ["-use-single-module","-file"]) &&
    (inspect lib sample (s ++ [10]) a).isNone &&
    (inspect (!lib) sample s a).isNone &&
    (inspect lib sample (List.replicate 65537 0) a).isNone &&
    decide (submit lib sample (s ++ [10]) false a = some a)

#guard attempted false
#guard attempted true

open ThorHandoffFiles
def physical (lib : Bool) := Id.run do
  let f := ThorSharedPilot.exampleFile lib
  let s := text .thor lib f
  let t := ThorSharedOutput.full (salt sample s) lib f
  let i := Input.file "pilot.thor" s
  let o := Entry.odin "pilot.odin" t
  let go := fun xs ys => launch lib sample s xs (command lib) ys
  return go [.shared,i,.shared,.shared] [.unrelated,o,.unrelated] &&
    [[i,i],[.shared],[.invalid,i],[i,.invalid],[Input.file "wrong.thor" s],
     [Input.file "pilot.thor" s.tail]].all (fun xs => !(go xs [o])) &&
    [[o,o],[.unrelated],[o,.invalid],[.invalid,o],[Entry.odin "pilot.odin" []],
     [Entry.odin "pilot.odin" (t ++ [0])]].all (fun ys => !(go [i] ys))

#guard physical true
#guard physical false

-- Run the physical directory path from the discovery loop. Separate
-- normal fallback on other grammars from a mismatch on this grammar.
def driver (lib : Bool) := Id.run do
  let f := ThorSharedPilot.exampleFile lib
  let s := text .thor lib f
  let t := ThorSharedOutput.full (salt sample s) lib f
  let files := [Local.unrelated, .thor s, .unrelated]
  let xs := [Input.shared, .file "pilot.thor" s]
  let ys := [Entry.unrelated, .odin "pilot.odin" t]
  let args := (command lib).2.1
  let mirror := [("ODIN_ROOT",some "mirror")]
  let go := fun sdk cwd env retry name extra os =>
    attempt lib sample files xs sdk cwd env retry name (args ++ extra) os
  let again := fun env os => go (some "mirror") none env true "odin" ["-thread-count:1"] os
  return scan none files == some s && (scan none (.odin :: files)).isNone &&
    (scan none (files ++ [.thor s])).isNone && (scan none (files ++ [.odin])).isNone &&
    (scan none [.unrelated]).isNone &&
    go none none [] false "odin" [] ys && again mirror ys &&
    !(go none none mirror false "odin" [] ys) &&
    !(go none none [("ODIN_ROOT",none)] false "odin" [] ys) &&
    !(go none (some "elsewhere") [] false "odin" [] ys) &&
    !(go none none [] false "other" [] ys) &&
    !(go none none [] false "odin" ["-thread-count:1"] ys) &&
    !(again [] ys) && !(again [("ODIN_ROOT",some "changed")] ys) &&
    !(again (mirror ++ [("EXTRA",some "value")]) ys) &&
    !(again mirror [.odin "pilot.odin" (t.dropLast ++ [32])]) &&
    !(again mirror (ys ++ ys)) && !(again mirror [.invalid])

#guard driver false
#guard driver true
