import ThorSharedRender

/- Shared directory build, normalized to one physical source and a managed
   destination. The emitted image, including helpers, is opened through
   the path in the command. A directory is never a single-file build. -/
namespace ThorSharedRoute
open ThorScalar ThorScalarDelivery ThorSharedRender
open ThorInput (word)
open ThorSharedOutput (full validSalt targetFile shadowed)
open ThorShipStore (Key Event fetch fresh)
open ThorShipReads (World run chain)
open ThorShipBoundary (compile)
open ThorShipPublish (image path emit)
open ThorIndexPublish (Disk publish Tracked)
open ThorJoinDriver (drive Exit)
open ThorBoundary (Refines)
set_option maxRecDepth 8192

def key (lib : Bool) : Key := (.arena,if lib then "object" else "application")
def request (lib : Bool) (h : History) : Request :=
  ⟨lib,if lib then [.object,.noEntry,.singleModule] else [],0,h⟩
def flags (lib : Bool) : List String :=
  if lib then ["-build-mode:obj","-no-entry-point","-use-single-module"] else []
def job (lib : Bool) : ThorShipInput.Request :=
  ⟨.build,("darwin","arm64"),flags lib,[],[]⟩
def dirs : List (String × Bool) := [(".",false)]
def input (s : Bytes) : ThorFrontDiscovery.Image :=
  {disk := [⟨"input","pilot.thor",s.map UInt8.toNat⟩],system := "darwin",arch := "arm64"}

theorem arguments (lib h) :
    (request lib h).flags.map ThorScalarDriver.spell = (job lib).flags ∧
    ThorJoinEntry.classify "build" ("."::flags lib) (flags lib) false true = .translate .native ∧
    ThorJoinEntry.source ("."::flags lib) = "." := by cases lib <;> exact ⟨rfl,rfl,rfl⟩

-- The directory abstraction lists source candidates. Reads of other
-- resources are arbitrary. These premises constrain only input data.
def present (w : World) (s : Bytes) :=
  w (.binding ".") = some (.resolved "input") ∧
  w (.listing "input") = some (.members ["pilot.thor"]) ∧
  w (.file "input" "pilot.thor") = some (.data (s.map UInt8.toNat))

theorem snapshot {w s} (lib) (files : present w s) :
    run w (ThorShipInput.snapshot (job lib) dirs) = some (input s) := by
  obtain ⟨a,b,c⟩ := files
  have dir : run w (ThorShipInput.directory ThorFrontDiscovery.sourceName ".") =
        some [ThorFrontDiscovery.Entry.mk "input" "pilot.thor" (s.map UInt8.toNat)] := by
    simp only [ThorShipInput.directory,run,a,Option.bind_some,b]
    rw [show List.filter ThorFrontDiscovery.sourceName ["pilot.thor"] = ["pilot.thor"] by decide +kernel, ite_eq_left (by simp)]
    change run w (ThorShipInput.collect (ThorShipInput.load "input") ["pilot.thor"]) = _
    rw [ThorShipInput.gather,List.mapM_cons]
    simp [ThorShipInput.load,run,c]
  have all : run w (ThorShipInput.collect (fun (p,b) =>
      ThorShipInput.directory (if b then ThorShipInput.support else ThorFrontDiscovery.sourceName) p)
      dirs) = some [(input s).disk] := by
    rw [ThorShipInput.gather]
    simp [dirs,List.mapM_cons,dir,input]
  have conf : ThorShipInput.config (job lib) = some {(input s) with disk := []} := by
    change ThorShipInput.config (job lib) = some ⟨[],[],[],"darwin","arm64",false⟩
    cases lib <;> decide +kernel
  rw [ThorShipInput.snapshot,conf]
  simp only [chain,all,Option.bind_some]
  rfl

-- Normalize installation-specific paths only. Keep the native collection
-- order, mode flags and automatically supplied arguments in the model.
def collections := ["-collection:__thor_project=out",
  "-collection:__thor_runtime=runtime","-collection:thor=runtime"]

def opts (lib : Bool) : ThorShipCall.Options :=
  ⟨"odin","out",false,flags lib ++ collections,[],"bin",false⟩
def output (lib : Bool) (raw : Bytes) : ThorShipBoundary.Result :=
  (fun _ => [],[("out","pilot.odin",.generated "pilot.thor" 0 0 (raw.map UInt8.toNat))],[],opts lib)

-- Version the entire pure calculation by the saved program. Replaying a
-- stored packet still requires re-observation of its complete read trace.
abbrev Reader := Key → ThorFrontDiscovery.Image → Option Parts
def produceWith (reader : Reader) (salt : Bytes) : ThorShipBoundary.Lower := fun k img =>
  match reader k img with
  | none => .fail
  | some parts => .done (output (k.2 == "object") (write salt parts))

def programWith (reader : Reader) (salt : Bytes) :=
  compile (fun k => job (k.2 == "object")) (fun _ => dirs) (produceWith reader salt)

def invoke (lib : Bool) (o : ThorShipCall.Options) :=
  drive (ε:=Unit) (job lib) false false .declined (.ok o) (.error ()) (fun _ => .ok 0)

def deliver (d : Disk) (lib : Bool) (out : ThorShipBoundary.Result) :
    Option (ThorShipCall.Call × Disk) :=
  let (orig,fs,aux,o) := out
  match invoke lib o with
  | .ok (.invoke .build c) => some (c,publish d (image (emit orig fs ++ aux)))
  | _ => none

def buildWith (reader : Reader) (lib : Bool) (salt : Bytes) (es : List Event) (slot : Nat) (w : World) (d : Disk) :=
  (fetch (programWith reader salt) es slot (key lib) w).bind fun (_,out) => deliver d lib out

def build := buildWith (prepare true)

def scope (p : ThorInput.Bytes) :=
  (word "out/").isPrefixOf p && (word ".odin").isSuffixOf p

def packageImage (raw : Bytes) := image [(path "out" "pilot.odin",raw.map UInt8.toNat)]
def command (lib : Bool) : ThorShipCall.Call :=
  ("odin",["build","out"] ++ flags lib ++ collections ++ ["-json-errors","-out:bin","-max-error-count:10000"],[])

def consumeDir (c : ThorShipCall.Call) (d : Disk) : Option Bytes :=
  match c.2.1 with
  | "build"::dir::args =>
    if args.contains "-file" then none else (d.files (path dir "pilot.odin")).map decode
  | _ => none

theorem issued (d lib raw) :
    deliver d lib (output lib raw) = some (command lib,publish d (packageImage raw)) := by
  have act : invoke lib (opts lib) = .ok (.invoke .build (command lib)) := by
    have ok : (invoke lib (opts lib)).toOption = some (.invoke .build (command lib)) := by
      cases lib <;> decide +kernel
    generalize invoke lib (opts lib) = z at *
    cases z <;> simp_all [Except.toOption]
  simp only [output,deliver,act]
  change some (command lib,publish d (image [(path "out" "pilot.odin",(raw.map UInt8.toNat) ++ [])])) = _
  rw [List.append_nil]
  rfl

theorem consumed (lib d raw) :
    consumeDir (command lib) (publish d (packageImage raw)) = some raw := by
  have noFile : ((command lib).2.1.drop 2).contains "-file" = false := by cases lib <;> decide +kernel
  change (if ((command lib).2.1.drop 2).contains "-file" then none else
    ((publish d (packageImage raw)).files (path "out" "pilot.odin")).map decode) = _
  rw [noFile,ite_eq_right (by decide)]
  change ((publish d (packageImage raw)).files (path "out" "pilot.odin")).map decode = _
  rw [ThorShipPublish.installed d _ (raw.map UInt8.toNat) (by simp [packageImage,image])]
  simp [decode,Function.comp_def]

-- Compare the small edit plan, never a presumed successful build. This
-- decidable check is performed in the kernel for each instantiation below.
def matchesFile (lib : Bool) (f : File) :=
  prepare true (key lib) (input (text .thor lib f)) = some (expected lib f)

theorem availableWith (reader : Reader) {lib f w}
    (checked : reader (key lib) (input (text .thor lib f)) = some (expected lib f))
    (files : present w (text .thor lib f)) (salt es slot d) :
    buildWith reader lib salt es slot w d =
      some (command lib,publish d (packageImage (full salt lib f))) := by
  have isObj : ((key lib).2 == "object") = lib := by cases lib <;> rfl
  unfold buildWith programWith
  rw [fresh,compile,chain]
  simp only [isObj,snapshot lib files,Option.bind_some,chain,produceWith,checked,printed,run,issued]

theorem available {lib f w} (checked : matchesFile lib f)
    (files : present w (text .thor lib f)) (salt es slot d) :
    build lib salt es slot w d =
      some (command lib,publish d (packageImage (full salt lib f))) := by
  exact availableWith (prepare true) checked files salt es slot d

-- Independent of all admitted cache events, previous output, the salt,
-- every argument value and caller state.
def Preserved (lib : Bool) (f : File) (W : Type) (salt : Bytes) (es : List Event)
    (slot : Nat) (w : World) (d : Disk) (h : History) :=
  (request lib h).flags.map ThorScalarDriver.spell = (job lib).flags ∧
  ThorJoinEntry.classify "build" ("."::flags lib) (flags lib) false true = .translate .native ∧
  ThorJoinEntry.source ("."::flags lib) = "." ∧
  domain (request lib h) (text .thor lib f) ∧
  ∃ final raw, build lib salt es slot w d = some (command lib,final) ∧
    consumeDir (command lib) final = some raw ∧
    (∀ p, scope p = true → final.files p = packageImage raw p) ∧
    Refines (source 64 W) (targetFile 64 W salt (shadowed f))
      (request lib h) (text .thor lib f) raw

theorem transfer {lib f w d salt} (valid : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (checked : matchesFile lib f)
    (files : present w (text .thor lib f)) (managed : Tracked scope d)
    (freshName : validSalt salt) (W : Type) (es slot h) :
    Preserved lib f W salt es slot w d h := by
  have ordinaryOpts : ordinary (request lib h) = true := by cases lib <;> rfl
  exact ⟨(arguments lib h).1,(arguments lib h).2.1,(arguments lib h).2.2,⟨ordinaryOpts,size,f,valid,rfl⟩,_,_,available checked files salt es slot d,
    consumed lib d _,ThorIndexPublish.exact_files managed _,
    ThorSharedOutput.preserves (by decide) W _ freshName valid⟩
end ThorSharedRoute
