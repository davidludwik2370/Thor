import ThorC1Driver

namespace C1Test
open ThorC1Input ThorC1Driver
open ThorParsedHost (cold)
open ThorInput (word)
set_option maxRecDepth 24000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 42000000

def opts : ThorParsedJobs.Settings := ⟨⟨.normal,false,[1],[1],[],[],2⟩,{},[],{limit := 2048}⟩
def req : ThorParsedDelivery.Request := ⟨"in",[("DBG",false)],64,64,opts,"main"⟩
def args : ThorShipInput.Request :=
  ⟨.run,("darwin","arm64"),["-define:DBG=false","-define:DBG=true"],[],[]⟩
def root := [("project",false)]
def raw := word "package main\nmain::proc(){x:>2}"
def host : ThorShipReads.World
  | .binding "project" => some (.resolved "in")
  | .listing "in" => some (.members ["a.thor","ignore.txt"])
  | .file "in" "a.thor" => some (.data raw)
  | _ => none

def good (r : ThorShipInput.Request) (w := host) :=
  match launch req cold r root w with
  | some (.delivered _) => true
  | _ => false
def invalid (xs : List String) :=
  (launch req cold {args with flags := xs} root host).isNone
#guard good args
#guard !good args (fun _ => none)
#guard (launch req cold args (root ++ root) host).isNone
#guard (launch req cold args root (fun q => if q == .listing "in" then
  some (.members ["a.thor","a.thor"]) else host q)).isNone
#guard (launch req cold args root (fun q => if q == .file "in" "a.thor" then
  some .missing else host q)).isNone
#guard (launch req cold args root (fun q => if q == .file "in" "a.thor" then
  some (.resolved "unrelated") else host q)).isNone
#guard !good {args with overlays := [⟨"in","a.thor",word "package main\nmain::proc(){x:>2;x=3}"⟩]}
#guard (load {args with collections := [("a","b"),("a","c")]} []).isNone
#guard (load {args with action := .test} []).any fun (i,_) =>
  i.testing && i.system == "darwin" && i.arch == "arm64"
#guard (load {args with flags := ["-build-mode:test","-target:linux_amd64"]} []).any fun (i,_) =>
  i.testing && i.system == "linux" && i.arch == "amd64"
#guard (load {args with flags := ["-build-mode:test","-define:X=false","-define:X=true"]} []).any
  fun (_,f) => f == [("X",false),("X",true)]
#guard lookup "DBG" args.flags == some true && lookup "DBG" args.flags.reverse == some false
#guard lookup "D" args.flags == none
#guard invalid ["-target:a_b","-target:a_b"] && invalid ["-target:darwin"]
#guard invalid ["-target:_arm64"] && invalid ["-target:darwin_"]
#guard invalid ["-define:=true"] && invalid ["-define:X=True"] && invalid ["-define:X==true"]
#guard invalid ["-define:X=1"] && invalid ["-define:X=true","-other"]

-- Repeated definitions survive unrelated options in their original order.
#guard (flags ["-define:X=true","-target:linux_arm64","-define:X=true",
  "-build-mode:test","-define:X=false"]).any fun rows =>
    rows.map encode == ["-define:X=true","-define:X=true","-define:X=false"]

-- Consume the combined theorem, including the unsupported and rejected
-- branches. A changed resource budget need not make graph reads succeed.
example (r img) (h : ThorParsedHost.History) (n m x y) (one : expected r img = some x)
    (two : expected {r with fuel := n, limit := m} img = some y) : x = y :=
  ((composition r img h).2.1 x one).2 n m y two

example (r img h d) (bad : ThorParsedDelivery.dispatch r img h = .reject d) :
    ∀ n m prior, ThorParsedDelivery.dispatch {r with fuel := n, limit := m} img prior = .reject d := by
  have result := (composition r img h).2.2.2
  rw [bad] at result
  exact result.2.2
#print axioms ThorC1Driver.fromRequest
end C1Test
