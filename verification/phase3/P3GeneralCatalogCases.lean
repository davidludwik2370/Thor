import P3GeneralCatalog

namespace Production.Standard.General.Source.Sequence.Fold.Catalog.Tests
open PartC
set_option autoImplicit false

def gate : Callee := (("b.thor",1,2),[])
def yes : Answers := fun k => if k == gate then some true else none
def flag (b : Bool) : Path := [([gate],b)]
def name (s : String) (file : String) (privateFile := false) : Names.Entry :=
  ⟨s,(file,4,6),if privateFile then .fileOnly else .external,[]⟩
def member : Names.Entry := name "count" "lib.thor"
def library : Unit :=
  ⟨"lib","lib",("lib",0,0),[⟨"lib.thor",[
    ⟨[],member⟩,⟨flag false,⟨"later",("lib.thor",7,9),.external,[]⟩⟩],[]⟩]⟩
def file (req : Names.Request) (entries : List (Guarded Names.Entry) := []) : File :=
  ⟨"a.thor",entries,[⟨[],library.identity,library.name,req,("a.thor",0,1),[]⟩]⟩
def app (a : File) : Unit :=
  ⟨"app","main",("main",0,0),[a,⟨"b.thor",[
    ⟨flag true,name "n" "b.thor"⟩,
    ⟨flag false,⟨"n",("b.thor",8,10),.external,[]⟩⟩],[]⟩]⟩
def project (a : File) : Project := ⟨[],[app a,library]⟩
def useAt (name : String) : UseSite := ⟨("a.thor",0,1),name,none,[]⟩

theorem activeOnly :
    resolve (project (file .all)) yes (useAt "n") = some (name "n" "b.thor") ∧
    resolve (project (file .all)) (fun _ => none) (useAt "n") = none ∧
    resolve (project (file .all)) yes (useAt "later") = none ∧
    resolve (project (file .all)) yes ⟨("b.thor",9,10),"count",none,[]⟩ = none :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem liveGlobal :
    resolve (project (file (.selected none "count" []))) yes (useAt "count") = some member ∧
    resolve (project (file (.selected none "count" []))) yes
      ⟨("a.thor",0,1),"lib",some "count",[]⟩ = some member ∧
    resolve (project (file .all)) yes (useAt "count") = some member :=
  ⟨rfl,rfl,rfl⟩

theorem collision :
    let a := file .all [⟨[],name "later" "a.thor"⟩]
    let b := file (.selected none "later" [])
    scope (project a) yes (app a) a = none ∧ scope (project b) yes (app b) b = none :=
  ⟨rfl,rfl⟩

theorem localOnly :
    let a := file .all [⟨[],name "n" "a.thor" true⟩]
    resolve (project a) yes (useAt "n") = some (name "n" "a.thor" true) ∧
    resolve (project a) yes ⟨("b.thor",9,10),"n",none,[]⟩ = some (name "n" "b.thor") :=
  ⟨rfl,rfl⟩

-- A selected name belongs to this file, even if a different file
-- declares a package-visible name with the same spelling.
theorem selectionBeforeSibling :
    let a := file (.selected (some "_") "count" [])
    let b : File := ⟨"b.thor",[⟨[],name "count" "b.thor"⟩],[]⟩
    let p : Project := ⟨[],[{app a with files := [a,b]},library]⟩
    resolve p yes (useAt "count") = some member ∧
    resolve p yes ⟨("b.thor",9,10),"count",none,[]⟩ = some (name "count" "b.thor") :=
  ⟨rfl,rfl⟩

theorem comma :
    active yes [([gate,(("unused",0,0),[])],true)] = some true ∧
    active yes [([gate],false),([(("unreached",0,0),[])],true)] = some false ∧
    active yes [([(("pending",0,0),[]),gate],true)] = none :=
  ⟨rfl,rfl,rfl⟩

end Production.Standard.General.Source.Sequence.Fold.Catalog.Tests
