import ExitApply

namespace Practical.Exit.Checks
open PartC Production Production.Native Production.Standard.Final
set_option autoImplicit false

def platform : Platform :=
  ⟨("macos","arm64"),[],[],[],fun _ => none,fun _ => [],fun _ => 1⟩
def attempt : Attempt := ⟨platform,[],fun _ => [],fun _ => 0⟩
def input : Input := ⟨"/p",["build","."],[],[],fun _ => none⟩
def image : Binary := ⟨"/p/p",[65]⟩
def program : List Native.Event :=
  [.select [("p.odin",[3])] [] [],.invoke ("odin",["build","p.odin","-out:/p/p"],[]),
   .linked image,.published image]
def fixture : Processor where
  State := List Native.Event
  build _ _ _ := some [1]
  start _ := program
  step
    | [] => .exit 0 none
    | e::tail => .next (some e) tail
  execute _ _ _ _ := False
  resume _ _ _ _ := False

def ticket : Receipt fixture :=
  ⟨[1],[],program.foldl record (empty input),0,none⟩

theorem recorded :
    observed attempt input ticket ∧
    Seen attempt input ticket (.published image) ∧
    ¬observed attempt input {ticket with code := 1} := by
  have path : ∀ es log, Prefix fixture es log [] (es.foldl record log) := by
    intro es
    induction es with
    | nil => exact fun log => Prefix.here (cpu:=fixture) [] log
    | cons e es ih => exact fun log => Prefix.step (cpu:=fixture) (op := some e) (next := es) rfl (ih _)
  have hit : observed attempt input ticket := ⟨rfl,path program (empty input),rfl⟩
  exact ⟨hit,installed hit.2.1 (List.mem_singleton_self image) rfl,
    no_substitute hit (.inr (.inr (.inl (by decide))))⟩

theorem unrelated :
    addressed fixture attempt input (some (initial Revision.sources attempt input [1],ticket)) ∧
    ¬addressed fixture attempt input (some (initial Revision.sources
      {attempt with choices := fun _ => 1} input [1],ticket)) := by
  refine ⟨⟨ticket,rfl,recorded.1⟩,wrong_boot (.inl ?_)⟩
  intro same
  have wrong : (1:Nat) = 0 := congrArg (fun a : Attempt => a.choices 0) same
  contradiction

theorem files :
    External.imageAt [("/p/p",[65])] image.path = some image ∧
    External.imageAt [("/p/p",[66])] image.path ≠ some image ∧
    External.imageAt [] image.path = none ∧
    External.imageAt [("/p/p",[65]),("/p/p",[65])] image.path = none ∧
    Client.shell (.finite [] (.exit 23) ⟨[],[],[],[],[],[]⟩) (some 23) ∧
    ¬Client.shell (.finite [] (.exit 23) ⟨[],[],[],[],[],[]⟩) (some 0) := by
  refine ⟨rfl,?_,rfl,rfl,rfl,?_⟩
  · change some (Binary.mk _ [66]) ≠ some (Binary.mk _ [65])
    simp
  · change ¬some (0:Int) = some 23
    decide

def edits : Corrections.Batch := [⟨"/p","x.thor",[10],[11]⟩]
def edited : Input := Corrections.revised input edits

theorem snapshot :
    edited.source (.file "/p" "x.thor") = some (.data [11]) ∧
    edited.source (.file "/p" "y.thor") = none ∧
    (Corrections.revised edited edits).source = edited.source ∧
    (Corrections.revised edited [⟨"/p","x.thor",[11],[12]⟩]).source (.file "/p" "x.thor")
        ≠ edited.source (.file "/p" "x.thor") := by
  exact ⟨rfl,rfl,congrArg Input.source (Apply.idempotent input edits),by decide +kernel⟩

end Practical.Exit.Checks
