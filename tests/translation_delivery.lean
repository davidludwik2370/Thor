import ThorShipBoundary

open ThorShipInput ThorShipStore ThorShipReads ThorShipPublish ThorShipCall
open ThorIndexPublish (publish between)
open ThorShipPlan (Action)

def request (action : Action) (flags : List String := []) : Request :=
  ⟨action,("darwin","arm64"),flags,[("lib","/r")],[⟨"/r","p.thor",[99]⟩]⟩

def world (ns : List String) (v : Value) : World
  | .binding "app" => some (.resolved "/r")
  | .listing "/r" => some (.members ns)
  | .file "/r" "p.thor" => some v
  | .file "/r" "a.odin" => some (.data [1])
  | .file "/r" "z_test.odin" => some (.data [4])
  | .tool "odin" => some (.data [42])
  | .environment "X" => some (.resolved "inherited")
  | .environment _ => some .missing
  | _ => none

def ns := ["z_test.odin","readme","p.thor","a.odin"]
def baseline := world ns (.data [2])
def source (shared : Bool) (w := baseline) :=
  run w (snapshot (request .test ["-target:linux_amd64"]) [("app",shared)])

def k : Key := (.helper,"key")
def jobs : Program (Option ThorInput.Bytes) := fun _ => resource "app" "p.thor"
def events : List Event := [.write 2 k baseline true,.pending,.interrupt,.relocate 5 2,.evict 2]
def packet := events.foldl (step jobs) []
def opts : Options := ⟨"odin","file x",true,["-out:ü"],[("X","override")],"bad",false⟩
def args : Call := ("odin",["build","file x","-file","-out:ü","-json-errors",
  "-build-mode:test","-max-error-count:10000"],[("X","override")])
def disk : ThorIndexPublish.Disk := ⟨image [([0],[5]),([1],[6])],(· == [1])⟩
def desired : ThorIndexPublish.Files := image [([2],[7])]
def interrupted := between (between disk desired (· == [2])) (image [([3],[8])]) (· == [3])
def finalDisk := publish interrupted desired

def tests : List Bool := [
  (config (request .run ["-target:linux_amd64","-target:linux_amd64"])).isNone,
  (config (request .check ["-target:_x"])).isNone,
  (config (request .check ["-target:a_b_c"])).isNone,
  (config (request .run)).any (fun i => !i.testing && i.arch == "arm64"),
  (config (request .vet ["-build-mode:test"])).any (·.testing),
  (source false).any (fun i => i.system == "linux" && i.arch == "amd64" && i.testing &&
    (i.disk.map (·.name)) == ["a.odin","p.thor","z_test.odin"] &&
    ((ThorFrontDiscovery.files i).map (·.raw)) == [[99],[1],[4]]),
  (source true).any (fun i => (i.disk.map (·.name)) == ["a.odin","p.thor"]),
  (source false (world ("a.odin"::ns) (.data [3]))).isNone,
  (source false (world ns .missing)).isNone,
  (run baseline (snapshot (request .build) [("app",false),("app",true)])).isNone,
  (run baseline (snapshot (request .build) [("absent",true)])).isNone,
  ThorShipRecords.resolve "x" [("x","a"),("y","b"),("x","c")] == some "c",
  ThorShipRecords.fields [1,2] [3] [4] != ThorShipRecords.fields [1] [2,3] [4],
  probe packet 5 k baseline == some (some [2]),
  (probe packet 2 k baseline).isNone,
  (probe packet 5 (.evaluation,"key") baseline).isNone,
  (probe packet 5 (.helper,"other") baseline).isNone,
  (probe packet 5 k (world ns (.data [3]))).isNone,
  (probe packet 5 k (fun _ => none)).isNone,
  (probe packet 5 k (fun q => if q == .binding "app" then some (.resolved "/moved")
    else baseline q)).isNone,
  (probe (step jobs packet (.write 5 k baseline false)) 5 k baseline).isNone,
  (probe (step jobs packet .clear) 5 k baseline).isNone,
  fetch jobs events 5 k (world ns .missing) == some none,
  fetch jobs events 5 k (world ns (.data [7])) == some (some [7]),
  (probe (step jobs [] (.write 5 k (world ns .missing) true)) 5 k baseline).isNone,
  (probe (step (fun _ => snapshot (request .run) [("app",false)]) []
    (.write 5 k baseline true)) 5 k (world ("more.odin"::ns) (.data [2]))).isNone,
  finalDisk.files [0] == some [5], (finalDisk.files [1]).isNone,
  finalDisk.files [2] == some [7], (finalDisk.files [3]).isNone,
  !check (fun _ => true) desired [[0],[2]],
  check (· != [0]) desired [[2]],
  !decide (names [([2],[1]),([2],[2])]).Nodup,
  call (request .test) opts == some args,
  (call (request .transpile) opts).isNone,
  (call (request .vet ["-build-mode:test"]) opts).any (fun c => c.2.1.head? == some "build"),
  (call (request .vet) opts).any (fun c => c.2.1.head? == some "check"),
  (call (request .run ["-max-error-count:8"]) {opts with flags := ["-max-error-count:8"]}).any
    (fun c => c.2.1 == ["build","file x","-file","-max-error-count:8","-json-errors","-out:bad"]),
  (call (request .check) {opts with raw := true,flags := []}).any
    (fun c => c.2.1 == ["check","file x","-file"]),
  run baseline (observe args ["X","Y"]) == some ([42],[some "override",none]),
  (run (fun _ => none) (observe args [])).isNone,
  (retry ("odin",["build","-use-separate-modules","x"],[])).2.1 ==
    ["build","x","-use-single-module"]]


def diamond : ThorFrontWalk.Edges
  | "app" => some ["middle","leaf"]
  | "middle" => some ["leaf"]
  | "leaf" => some []
  | _ => none

def reached := ["app","middle","leaf"]
def proper := ["leaf","middle","app"]
def runtime := ThorShipSupport.supportFiles "out" true "app"
def supportTests : List Bool := [
  ThorShipSupport.schedule diamond reached proper,
  !ThorShipSupport.schedule diamond reached reached,
  !ThorShipSupport.schedule diamond reached ["middle","leaf","app"],
  !ThorShipSupport.schedule diamond reached ["leaf","middle"],
  !ThorShipSupport.schedule diamond reached ("extra"::proper),
  !ThorShipSupport.schedule diamond reached ("leaf"::proper),
  !ThorShipSupport.schedule (fun n => some [n]) ["cycle"] ["cycle"],
  run baseline runtime == some [(path "out" "a.odin",ThorPrintSyntax.bytes "#+vet !tabs\n" ++ [1]),
    (path "out" "p.thor",[2])],
  run baseline (ThorShipSupport.supportFiles "out" false "app") ==
    some [(path "out" "a.odin",[1]),(path "out" "p.thor",[2])],
  fetch (fun _ => runtime) [.write 5 k baseline true] 5 k
    (world ["p.thor","z_test.odin"] (.data [8])) == some [(path "out" "p.thor",[8])],
  (run (world ("b.odin"::ns) (.data [2])) runtime).isNone,
  (run (world ("z_test.thor"::ns) (.data [2])) runtime) == run baseline runtime]

#eval show IO Unit from do
  for (ok,i) in (tests ++ supportTests).zipIdx do
    unless ok do throw (IO.userError s!"delivery comparison {i}")
  IO.println "checked"
