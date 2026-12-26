import P3GeneralSourceJobCases

namespace Production.Standard.General.Source.Raw.Tests.SDKCases
open PartC RequestTests Process Request
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

def kit (sources : List (String × String)) : Platform :=
  {host with sdk := sources.map fun (key,content) =>
    ("/env/" ++ key,ThorFrontResolve.spelling content)}

def input (uses body : String) (cmd := "run") (extra := "") : Input :=
  files (uses ++ "\n" ++ extra ++ "\nspin::proc(){spin()}\nmain::proc(){" ++ body ++ "}") cmd

def outcome (p : Platform) (x : Input) : Option (List (List Value)) := do
  let z ← Compile.trial p x 4 800
  let .executable r := z.leaf | none
  guard z.log.isEmpty
  let q ← Flow.enter r.project.machine (Flow.initial [] [])
  guard (Flow.finish 700 q == success)
  return z.calls.map Prod.snd

def lib := "package fmt\nprintln::proc(x:int)->int{return x+1}\n"
def fmt := kit [("core/fmt/body.odin",lib)]
def uses := "import \"core:fmt\""
def app := input uses "if fmt.println(41)!=42{spin()}"
#guard outcome fmt app == Jobs.expected []
#guard outcome fmt (input uses "if #run fmt.println(41)!=42{spin()}") == Jobs.expected [42]
#guard outcome fmt (input "import _ \"core:fmt\" / println" "if println(41)!=42{spin()}") == Jobs.expected []
#guard (Compile.trial (kit [("core/misc/other.odin",lib)]) app 4 800).isNone
-- A change to the bytes changes the result, even for a name otherwise
-- covered by the platform interface. The calls have no console effects.
def changed := kit [("core/fmt/body.odin",lib.replace "+1" "+2")]
def changedApp := input uses "if #run fmt.println(41)!=43{spin()}"
#guard outcome changed changedApp == Jobs.expected [43]
#guard (outcome fmt changedApp).isNone
#guard outcome fmt (input uses "if fmt.println(41)!=42{spin()}" "build") == Jobs.expected []
#guard outcome fmt (input uses "if fmt.println(41)!=42{spin()}" "vet") == Jobs.expected []
#guard outcome fmt (input "import * \"core:fmt\"" "if println(41)!=42{spin()}") == Jobs.expected []
#guard outcome fmt (input "import f \"core:fmt\"" "if f.println(41)!=42{spin()}") == Jobs.expected []

def chain := [
  ("core/ops/a.odin","package ops\nimport \"base:arithmetic\"\nanswer::proc()->int{return arithmetic.inc(base())}\n"),
  ("core/ops/b.odin","package ops\nimport \"versions\"\nbase::proc()->int{return versions.default_value()}\n"),
  ("base/arithmetic/body.odin","package arithmetic\ninc::proc(n:int)->int{return n+1}\n"),
  ("core/ops/versions/data.odin","package versions\ndefault_value::proc()->int{return 41}\n")]
def useChain := "import \"core:ops\"\nimport other \"base:arithmetic\""
def result := "if ops.answer()!=42 || other.inc(20)!=21{spin()}"
#guard outcome (kit chain) (input useChain result) == Jobs.expected []
#guard outcome (kit chain.reverse) (input useChain result) == Jobs.expected []
#guard outcome (kit chain) (input useChain "if #run ops.answer()!=42{spin()}") == Jobs.expected [42]
#guard (Compile.trial (kit (chain.take 3)) (input useChain result) 4 800).isNone
#guard outcome (kit [("vendor/new/body.odin",lib.replace "package fmt" "package example")])
  (input "import mod \"vendor:new\"" "if mod.println(41)!=42{spin()}") == Jobs.expected []

def unavailable (sources : List (String × String)) (x := app) :=
  (Compile.trial (kit sources) x 4 800).isNone
#guard unavailable [("core/fmt/x.odin",lib),("core/fmt/x.odin",lib)]
#guard unavailable [("core/fmt/x.odin",lib),("core/fmt/y.odin","package other\nx::1\n")]
#guard unavailable [("core/fmt/x.odin","package fmt\nnot_a_decl ::\n")]
#guard unavailable [("core/fmt/x.thor",lib)]
#guard unavailable [("core/fmt/x.odin","package fmt\nprintln::fn(x:int)->int{return x+1}\n")]
#guard unavailable [("core/fmt/x_windows.odin",lib)]
#guard unavailable [("core/fmt/x.odin","#+build windows\n" ++ lib)]
#guard outcome (kit [("core/fmt/x_linux.odin",lib),("core/fmt/x_windows.odin","broken"),
  ("vendor/unrelated/a.odin","broken")]) app == Jobs.expected []
#guard outcome (kit [("core/fmt/a.odin",lib),("core/fmt/x.odin","#+build windows\npackage fmt\nbroken")])
  app == Jobs.expected []
#guard outcome (kit [("core/fmt/a.odin","broken")]) (files Request.simple) == Jobs.expected []
#guard (Compile.trial {fmt with resources := fun _ => none} app 4 800).isNone
#guard unavailable [("core/fmt/x.odin","package fmt\nimport \"core:fmt\"\n" ++
  "println::proc(x:int)->int{return x+1}\n")]

-- An explicit collection still uses the project reply.
def custom : Input :=
  let disk := app.source
  {app with argv := ["run","-collection:core=/local"]
            source := fun
              | .binding "/local/fmt" => some (.resolved "/real")
              | .listing "/real" => some (.members ["impl.odin"])
              | .file "/real" "impl.odin" => some (.data (ThorFrontResolve.spelling lib))
              | q => disk q}
#guard outcome changed custom == Jobs.expected []
#guard outcome (kit [("core/fmt/x.odin","broken")]) custom == Jobs.expected []
#guard (Compile.trial fmt {app with argv := custom.argv} 4 800).isNone


-- Actual transitive allocation effects must reach the caller even
-- when a name could have been mistaken for the abstract interface.
def scratch := "package fmt\nprintln::proc(x:int)->int{return inner(x)}\n" ++
  "inner::proc(x:int)->int{a:=make([]int,1);defer delete(a);return x+1}\n"
def mem := kit [("core/fmt/ops.odin",scratch)]
def restricted (cmd : String) := files (uses ++ "\n@(no_alloc) main::proc(){_ = fmt.println(41)}") cmd
def errorAt (p : Platform) (x : Input) := do
  let .invalid c [] := (← Compile.trial p x 4 800).leaf | none
  return (c.rule,c.location,c.related)

#guard outcome fmt (restricted "build") == Jobs.expected []
#guard outcome mem app == Jobs.expected []
def behindCall (cmd : String) :=
  errorAt mem (restricted cmd) == some ("attr-no-alloc",("/env/core/fmt/ops.odin",82,95),
    [("/p/main.thor",31,42),("/p/main.thor",60,75),("/env/core/fmt/ops.odin",45,53)])
#guard behindCall "build"
#guard behindCall "run"
#guard behindCall "vet"

-- Disjoint snapshots cannot silently take over one another's path.
def clash : Input :=
  let mixed := input ("import \"extra\"\n" ++ uses) "if fmt.println(41)!=42{spin()}"
  {mixed with source := fun
    | .binding "/p/extra" => some (.resolved "/env/core/fmt")
    | .listing "/env/core/fmt" => some (.members ["replacement.odin"])
    | .file "/env/core/fmt" "replacement.odin" => some (.data (ThorFrontResolve.spelling lib))
    | q => mixed.source q}
#guard (Compile.trial fmt clash 4 800).isNone
#guard unavailable [("core/fmt/body.odin",lib)]
  (input "import f \"core:../core/fmt\"" "_ = f.println(1)")
#guard unavailable [("core/fmt/body.odin",lib)]
  (input "import f \"core:/env/core/fmt/../fmt\"" "_ = f.println(1)")
#guard unavailable [("core/fmt/body.odin",lib)]
  (input "import f \"core:/other/lib\"" "_ = f.println(1)")
#guard (errorAt fmt (input "import _ \"core:fmt\" / missing" "")).map Prod.fst == some "names-import"
#guard outcome fmt (input uses "if #runtime fmt.println(41)!=42{spin()}") == Jobs.expected []
#guard outcome fmt (input uses "if #run alias(41)!=42{spin()}" "vet"
  "alias::proc(x:int)->int{return fmt.println(x)}") == Jobs.expected [42]


def wrap := "@(contract={.read(xs)}) size::proc(xs:[]int)->int{return measure.count(xs)}"
def caller := "xs:=make([]int,1);defer delete(xs);if size(xs)!=1{spin()}"
def measure (body : String) := kit [("core/measure/f.odin","package measure\ncount::proc(xs:[]int)->int{" ++ body ++ "}\n")]
def usingSize (cmd := "run") := files ("import \"core:measure\"\n" ++ wrap ++
  "\nmain::proc(){xs:=make([]int,1);_ = size(xs);delete(xs)}") cmd
def reads := measure "return len(xs)"
def writes := measure "xs[0]=1;return len(xs)"
def drops := measure "delete(xs);return 1"

-- Reading a body suffices for ordinary execution. An explicit contract
-- additionally needs a justified summary for the callee's slice input.
-- No implicit read permission on an arbitrary SDK parameter.
def direct := input "import \"core:measure\"" (caller.replace "size(xs)" "measure.count(xs)")
#guard outcome reads direct == Jobs.expected []
#guard outcome writes direct == Jobs.expected []
#guard (Compile.trial reads (usingSize "run") 4 800).isNone
#guard (Compile.trial writes (usingSize "run") 4 800).isNone
#guard (Compile.trial drops (usingSize "run") 4 800).isNone

def forward (effect : String) := files (uses ++ "\n@(contract={.read(xs)}) size::proc(xs:[]int)->int{" ++
  effect ++ "return fmt.println(len(xs))}\nmain::proc(){xs:=make([]int,1);n:=size(xs);delete(xs)}")
#guard (Compile.trial fmt (forward "") 4 800).isNone
#guard (Compile.trial fmt (forward "xs[0]=1;") 4 800).isNone

def localUse (body : String) (cmd := "build") (src := wrap) (ret := "_ = ") : Input :=
  files ("import measure \"calc\"\n" ++ src ++ "\nmain::proc(){xs:=make([]int,1);" ++ ret ++
    "size(xs);delete(xs)}") cmd ("package measure\ncount::proc(xs:[]int)->int{" ++ body ++ "}\n")

def localLeaf := "return len(xs)"
#guard outcome host (localUse localLeaf) == Jobs.expected []
#guard outcome host (localUse localLeaf "vet") == Jobs.expected []
#guard outcome host (localUse localLeaf "run") == Jobs.expected []
#guard outcome host (localUse localLeaf "build" wrap "n:=") == Jobs.expected []
#guard errorAt host (localUse "xs[0]=1;return len(xs)") ==
  some ("contract-read",("/p/main.thor",47,56),[("/p/main.thor",92,109)])
#guard errorAt host (localUse "delete(xs);return 1") ==
  some ("contract-read",("/p/main.thor",47,56),[("/p/main.thor",70,72)])
#guard errorAt host (localUse localLeaf "run" (wrap.replace "return measure" "xs[0]=1;return measure")) ==
  some ("contract-read",("/p/main.thor",47,56),[("/p/main.thor",85,92)])
#guard outcome host (localUse "xs[0]=1;return len(xs)" "build" (wrap.replace ".read" ".write")) ==
  Jobs.expected []
#guard (errorAt host (localUse "defer delete(xs);return 1" "vet")).map Prod.fst == some "contract-read"
#guard (errorAt host (localUse "v:=xs[:];v[0]=1;return len(v)" "run")).map Prod.fst ==
  some "contract-read"
#guard (Compile.trial host (localUse "if len(xs)>0{delete(xs)};return 1") 4 800).isNone
#guard (Compile.trial host (localUse "delete(xs);return len(xs)") 4 800).isNone

def surrounds (extra main : String) :=
  files (uses ++ "\n@(contract={.read(xs)}) size::proc(xs:[]int)->int{return len(xs)}\n" ++
    extra ++ "\nmain::proc(){" ++ main ++ "}") "run"
def use := "xs:=make([]int,1);n:=size(xs);delete(xs)"
def carry := "pass::proc(zs:[]int)->int{return size(zs)}"
def side := "bump::proc()->int{return fmt.println(1)}"
#guard outcome fmt (surrounds side use) == Jobs.expected []
#guard (Compile.trial fmt (surrounds side (use ++ ";k:=bump()")) 4 800).isNone
#guard (Compile.trial fmt (surrounds (side ++ "\n" ++ carry)
  ((use.replace "size(" "pass(") ++ ";k:=bump()")) 4 800).isNone
#guard outcome fmt (surrounds (side ++ "\ninside::proc(){" ++ use ++ "}") "inside();k:=bump()") ==
  Jobs.expected []

-- Each demand belongs to the original input. Swapping equal-typed
-- arguments must still select the right borrow and the right owner.
def pair (effects call : String) :=
  files ("other::proc(a,b:[]int){a[0]=b[0]}\n@(contract={" ++ effects ++
    "}) act::proc(x,y:[]int){" ++ call ++ "}\nmain::proc(){x:=make([]int,1);" ++
    "y:=make([]int,1);act(x,y);delete(y);delete(x)}")
#guard outcome host (pair ".read(x),.write(y)" "other(y,x)") == Jobs.expected []
#guard (errorAt host (pair ".read(x),.write(y)" "other(x,y)")).map Prod.fst == some "contract-read"
#guard outcome host (pair ".write(x),.read(y)" "other(a=x,b=y)") == Jobs.expected []

end Production.Standard.General.Source.Raw.Tests.SDKCases
