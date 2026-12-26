import P3GeneralSourceArenaRead
import P3GeneralSourceFormatCases

namespace Production.Standard.General.Source.Raw.Tests.ArenaCases
open PartC RequestTests Process Request Regional
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 18000000

def uses := "import b \"thor:basic\""
def install := "context.allocator=b.scoped_arena();"
def explicit := "a:=b.scoped_arena();"
def reset := "free_all(a);"
def reserve := "xs:=make([]int,3);"
def via := "ys:=make([]int,2,allocator=a);"
def init : Regional.Outcomes := fun _ _ => .success

def client (body : String) (imports := uses) (cmd := "run") (actual := "/src/runtime/basic") := do
  let x := FormatCases.sample body imports cmd
  let base := Physical.effective x
  let w : ThorShipReads.World := fun
    | .binding "/src/runtime/basic" => some (.resolved actual)
    | q => base q
  let i ← ThorShipReads.run w (Origins.prepare host (Origins.request x))
  let j := Requests.key (Reviewed.canonical i)
  let img ← config host j
  let fs ← parse {img with disk := j.entries} j.entries
  let s ← Service.client w (Packages.context host j) fs [.basic]
  Regional.program j s

def initial : Regional.State := {heap := ⟨Literal.initial,1⟩}

def execute (body : String) (imports := uses) (cmd := "run") (how := init) := do
  let code ← client body imports cmd
  (Regional.run how 0 code).run initial

-- Ordered by declaration. A view is live only if this specific
-- generation is still present. A nil view uses no allocation.
def survivors (body : String) (imports := uses) (cmd := "run") := do
  let (.ok _,s) ← execute body imports cmd | none
  guard (s.regions.isEmpty && s.current.isNone)
  let live := s.views.reverse.map fun (x : Callee × Window) => (readable s.heap x.2 0 x.2.size).isSome
  return (s.heap.shared.objects.length,live,s.heap.next)

def fault (body : String) (how : Regional.Outcomes) := do
  let (.error (_,why),s) ← execute body uses "run" how | none
  return (why,s.heap.shared.objects.length,s.regions.length,s.heap.next)

#guard (client install).isSome
#guard survivors install == some (0,[],2)
#guard survivors (install ++ reserve) == some (0,[false],3)
#guard survivors (explicit ++ reserve) == some (1,[true],3)
#guard survivors (explicit ++ reserve ++ via) == some (1,[true,false],4)
#guard survivors (explicit ++ via ++ reset ++ "zs:=make([]int,3,a)") == some (0,[false,false],4)
#guard survivors ("{" ++ install ++ reserve ++ "};" ++ reserve) == some (1,[false,true],4)

def choose := "context.allocator=a;"
def child := "c:=b.scoped_arena();"
def both := install ++ reserve ++ "{" ++ install ++ via.replace "allocator=a" "allocator=context.allocator" ++ "};"
def early := install ++ "{" ++ explicit ++ via ++ "return};" ++ reserve
def captured := install ++ "defer free_all(context.allocator);" ++ reserve ++ install ++ "zs:=make([]int,2)"
def shadow := explicit ++ "{" ++ explicit ++ via ++ "};" ++ via
def reroute := explicit ++ reserve ++ "old:=context.allocator;" ++ choose ++
  "z:=make([]int,3);context.allocator=old;" ++ via ++ "heap:=make([]int,1)"

#guard survivors (install ++ reserve) uses "build" == some (0,[false],3)
#guard survivors (install ++ reserve) uses "vet" == some (0,[false],3)
#guard survivors ("context.allocator=scoped_arena();" ++ reserve)
  "import _ \"thor:basic\" / scoped_arena" == some (0,[false],3)
#guard survivors (explicit ++ choose ++ reserve) == some (0,[false],3)
#guard survivors reroute == some (2,[true,false,false,true],6)
#guard survivors both == some (0,[false,false],5)
#guard survivors early == some (0,[false],4)
#guard survivors captured == some (0,[false,false],5)
#guard survivors shadow == some (0,[false,false],5)
#guard survivors (explicit ++ via ++ "alias:>a;defer free_all(alias);return") == some (0,[false],3)
#guard survivors (explicit ++ reset ++ reset ++ via) == some (0,[false],3)
#guard survivors (explicit ++ choose ++ "{" ++ child ++ "};" ++ reset ++ via) == some (0,[false],4)
#guard survivors (explicit ++ child ++ reset ++ via) == some (0,[false],4)
#guard survivors ("when true {" ++ install ++ "};" ++ reserve) == some (0,[false],3)
#guard survivors ("when true {{" ++ install ++ "}};" ++ reserve) == some (1,[true],3)
#guard survivors ("when false {" ++ install ++ "};" ++ reserve) == some (1,[true],2)
#guard survivors (explicit ++ "xs:=make([]int,0,a)") == some (0,[false],2)
#guard (execute (explicit ++ choose ++ child ++ reset)).isNone
#guard (client "b.scoped_arena()").isNone
#guard (client "_=b.scoped_arena()").isNone
#guard (client "context.temp_allocator=b.scoped_arena()").isNone
#guard (client "x:=b.scoped_arena(3)").isNone
#guard (client "b:=0;context.allocator=b.scoped_arena()").isNone
#guard (client install uses "run" "/other").isNone
#guard (client (explicit ++ "free_all:=0;" ++ reset)).isNone
#guard (client ("{" ++ explicit ++ "};" ++ via)).isNone
#guard (client (explicit ++ "make:=0;" ++ via)).isNone
#guard (client (explicit ++ "xs:=make([]int,1,wrong=a)")).isNone
#guard (client (explicit ++ "free_all()")).isNone
#guard (client ("{" ++ explicit ++ "};" ++ reset)).isNone

def oom := "scoped_arena: could not allocate arena management state"
def rejected := "scoped_arena: could not initialize the growing arena"
#guard fault (install ++ reserve) (fun _ _ => .noRecord) == some (oom,0,0,1)
#guard fault (install ++ reserve) (fun _ _ => .noArena) == some (rejected,0,0,2)
#guard fault (install ++ explicit) (fun _ i => if i == 2 then .noArena else .success) ==
  some (rejected,2,1,3)
#guard fault (explicit ++ child) (fun _ i => if i == 2 then .noArena else .success) ==
  some (rejected,1,1,3)
#guard fault (install ++ "xs:=make([]int,-1)") init == some ("Invalid slice length for make",1,1,2)


-- Inspect the state *before* block exit. Waiting until the automatic
-- destruction would hide a skipped reset or a reset of a sibling.
def interim : Option Bool := do
  let p := ("/p/main.thor",9,12)
  let (.ok a,s) ← openRegion initial p 1 1 .success | none
  let (.ok b,s) ← openRegion s p 1 2 .success | none
  let (x,s) ← backing s (some a) 3 ⟨"bytes",[1,2,3],[]⟩
  let alias ← x.project 1 1 true
  let (y,s) ← backing s (some b) 4 ⟨"bytes",[4],[]⟩
  let (z,s) ← backing s none 5 ⟨"bytes",[5],[]⟩
  let t ← Regional.reset s a
  guard ((readable t.heap alias 0 1).isNone && Flow.endable t.heap y && Flow.endable t.heap z)
  let (fresh,u) ← backing t (some a) 3 ⟨"bytes",[6,7,8],[]⟩
  guard (Flow.endable u.heap fresh && (readable u.heap alias 0 1).isNone)
  guard ((destroy u a).isNone && (destroy u b).isSome)
  let last ← destroy (← destroy u b) a
  return Flow.endable last.heap z && (readable last.heap fresh 0 1).isNone &&
    (readable last.heap y 0 1).isNone && (Regional.reset last a).isNone
#guard interim == some true

def blocked : Option Bool := do
  let (.ok a,s) ← openRegion initial ("x",0,1) 1 1 .success | none
  let (x,s) ← backing s (some a) 3 ⟨"bytes",[1],[]⟩
  let bad := {s with heap := retire s.heap x.base}
  return (Regional.reset bad a).isNone && (destroy bad a).isNone
#guard blocked == some true


end Production.Standard.General.Source.Raw.Tests.ArenaCases
