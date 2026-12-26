import P3GeneralFoldFootprint

namespace Production.Standard.General.Source.Sequence.Fold.Origin.Tests
open PartC Reference.Surface
set_option autoImplicit false

def pkg := Opened.projection "core:strings" "strings" ["clone"]
def decl : Names.Entry := ⟨"clone",("core:strings/clone",0,0),.external,[]⟩
def selected : NameAt := ⟨[("clone",.original decl)],"clone",none⟩
def qualified : NameAt := ⟨[("st",.namespaceAt pkg.contents.identity)],"st",some "clone"⟩
def localName : Names.Entry := ⟨"dup",("lib.thor",7,10),.fileOnly,[]⟩
def useAlias : NameAt := ⟨[("dup",.original localName),("st",.namespaceAt ("core:fmt",0,0))],"dup",none⟩
def source (c : Packages.Context) (a : Definition) : Environment :=
  ⟨{c with roots := []},[pkg],fun p => if p == localName.site then a else .declaration⟩
def sdk := Native.installed pkg.path pkg.contents.identity decl
def instanceKey : Callee := (decl.site,[])

def dictionary (env : Environment) : Vocabulary Primitive :=
  ⟨env,fun n k => if n == sdk && k == instanceKey then some (.core .cloneText) else none⟩

theorem keepsOrigin (c : Packages.Context) :
    Meaning (dictionary (source c (.alias qualified))) (.named useAlias instanceKey)
      (.core .cloneText) :=
  ⟨.original decl,sdk,
    .follow (a := .original localName) (y := qualified) rfl rfl
      (.terminal (a := .original decl) rfl rfl),rfl,rfl,rfl⟩

theorem sameImport (c : Packages.Context) :
    Meaning (dictionary (source c .storage)) (.named selected instanceKey) (.core .cloneText) :=
  ⟨.original decl,sdk,.terminal rfl rfl,rfl,rfl,rfl⟩

theorem stored (c : Packages.Context) (op) :
    ¬Meaning (dictionary (source c .storage)) (.named useAlias instanceKey) op :=
  noFallback (b := .original localName) (.terminal rfl rfl) rfl

theorem shadow (env : Environment) :
    lookup env {qualified with scope := ("st",.original localName)::qualified.scope} = none := rfl

theorem changedRoot (c : Packages.Context) (op) :
    let env := {(source c .storage) with context := {c with roots := [("core","project")]}}
    ¬Meaning (dictionary env) (.named qualified instanceKey) op := by
  dsimp only
  exact noFallback (b := .original decl) (.terminal rfl rfl) rfl

theorem cycle {env name a} (bound : lookup env name = some a)
    (same : redirect env a = some name) (result) : ¬Denotes env name result := by
  intro path
  induction path with
  | terminal found stop =>
    cases Option.some.inj (bound.symm.trans found)
    rw [stop] at same
    contradiction
  | follow found next _ ih =>
    cases Option.some.inj (bound.symm.trans found)
    cases Option.some.inj (same.symm.trans next)
    exact ih bound same

theorem wrongInstance {k path pkg d} (group : d.candidates.isEmpty = false)
    (excluded : k ∉ d.candidates) : ¬member k (.installed path pkg d) := by
  simpa [member,group]

end Production.Standard.General.Source.Sequence.Fold.Origin.Tests
