import P3FinalStation

/- A local check on the public build postcondition. This is a witness at
   the model boundary, not a run of the production compiler. -/
namespace Production.Standard.Final.Audit.BuildExit
open PartC (Input Platform Target Tree)
set_option autoImplicit false

def platform : Platform :=
  ⟨("macos","arm64"),[],[],[],fun _ => none,fun _ => [],fun _ => 1⟩
def input : Input := ⟨"/p",["build","."],[],[],fun _ => none⟩
def command : Argv.Command := ⟨.build,".",[],[],[]⟩
def binary : Native.Binary := ⟨"/p/p",[65]⟩
def call : ThorShipCall.Call := ("odin",["build","/generated","-out:/p/p"],[])
def files : Tree := [("/generated/main.odin",[65])]
def linked : Native.Record :=
  ([.select files [] [],.invoke call,.linked binary] : List Native.Event).foldl
    Native.record (Native.empty input)
def published := Native.record linked (.published binary)
def target : Target := ⟨files,[],some call,[(call,files)],[],[]⟩

theorem accepted :
    Client.Request input command .build ∧
    Client.Built platform input command "odin" published 0 ∧
    published.published = [binary] ∧
    ∀ out, Native.finalize published 0 out = .done target := by
  refine ⟨⟨?_,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,binary,?_,rfl⟩,rfl,fun _ => rfl⟩
  · decide +kernel
  · refine ⟨by decide +kernel,by decide +kernel,rfl,?_,
      "/generated",["-out:/p/p"],[],files,rfl,by decide +kernel,"/p/p",by decide +kernel,by decide +kernel⟩
    exact Or.inr (by decide +kernel)

open External

inductive Point where
  | publish | work | finish

def present : Tree := [(binary.path,binary.contents)]
def changed : Tree := [(binary.path,[66])]

-- All three histories publish the same file. One private transition
-- separates publication from exit. Only the final disk varies.
def machine (atExit : Tree) : Machine where
  State := Point
  load _ := .publish
  current
    | .publish => .publish binary.path
    | .work => .internal
    | .finish => .exit 0
  advance q _ := match q with
    | .publish => .work
    | _ => .finish
  files
    | .finish => atExit
    | _ => present
  stdout _ := []
  child q result := result = .advance none q

def point (q : Point) : External.Cursor Point := ⟨platform,input.cwd,q,none⟩

-- Same publication, no additional log event, same exit and same accepted
-- result. No properties of a particular external compiler enter the suffix.
theorem indistinguishable (tools : External.Tools) (fs : Tree) :
    External.step tools (machine fs) (point .publish) =
      .step (.advance (some (.published binary)) (point .work)) ∧
    External.step tools (machine fs) (point .work) =
      .step (.advance none (point .finish)) ∧
    External.step tools (machine fs) (point .finish) = .step (.exit 0 none) ∧
    (machine fs).files (point .finish).point = fs ∧
    Client.Built platform input command "odin" published 0 ∧
    Native.finalize published 0 none = .done target := by
  have h : imageAt present binary.path = some binary := by decide +kernel
  refine ⟨?_,rfl,rfl,rfl,accepted.2.1,accepted.2.2.2 none⟩
  change (match imageAt present binary.path with
    | some image => Provision.Process.Driver.Command.step
        (.advance (some (.published image)) (point .work))
    | none => .step (.fault "missing published image")) = _
  rw [h]
  rfl

def kept (fs : Tree) :=
  imageAt ((machine fs).files (point .finish).point) binary.path = some binary

theorem differentDelivery : kept present ∧ ¬kept [] ∧ ¬kept changed := by
  unfold kept
  decide +kernel

end Production.Standard.Final.Audit.BuildExit
