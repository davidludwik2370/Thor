import P3GeneralNameRules
import P3GeneralCatalogCases

namespace Production.Standard.General.Source.NameRules.Tests
open PartC Reference.Surface Sequence.Fold Catalog.Tests
set_option autoImplicit false

def world := Catalog.Tests.project (file (.selected none "count" []))
def localVar := name "count" "a.thor" true
def before : Catalog.Block := ⟨[],[localVar],[]⟩
def after : Catalog.Block := ⟨[localVar],[],[]⟩
def useHere (blocks : List Catalog.Block) : Use := ⟨blocks,"count",none⟩
def atName : Occurrence := ⟨("a.thor",21,26),.thor,.inheritOdin .lookup,[gate],[]⟩
def environment (c : Packages.Context) : Origin.Environment :=
  ⟨c,Catalog.modules world yes,fun _ => .storage⟩

theorem initializer (c) :
    selects world yes (environment c) atName.atSource (useHere [before]) (.original member) ∧
    selects world yes (environment c) atName.atSource (useHere [after]) (.original localVar) ∧
    selects world yes (environment c) atName.atSource (useHere [⟨[],[],[localVar]⟩])
      (.original localVar) := by
  exact ⟨⟨_,rfl,.terminal rfl rfl⟩,⟨_,rfl,.terminal rfl rfl⟩,⟨_,rfl,.terminal rfl rfl⟩⟩

theorem sibling (c) :
    selects world yes (environment c) ("b.thor",21,26) (useHere []) (.builtin "count") ∧
    ¬selects world yes (environment c) ("b.thor",21,26) (useHere []) (.original member) := by
  have h : selects world yes (environment c) ("b.thor",21,26) (useHere []) (.builtin "count") :=
    ⟨_,rfl,.terminal rfl rfl⟩
  exact ⟨h,fun same => by cases unique h same⟩

theorem noRetry (c) :
    let b : Catalog.Block := ⟨[name "lib" "a.thor" true],[],[]⟩
    let n := locate world yes atName.atSource ⟨[b],"lib",some "count"⟩
    (n.bind (Origin.lookup (environment c))) = none ∧
    Catalog.visible ⟨[localVar],[localVar],[]⟩ = none ∧
    Catalog.visible ⟨[localVar],[],[localVar]⟩ = none ∧
    Catalog.visible ⟨[name "_" "a.thor"],[name "_" "a.thor"],[]⟩ = some [] :=
  ⟨rfl,rfl,rfl,rfl⟩

-- A local alias uses the file's import. At a use below another
-- declaration named count it must still point at the imported count.
def synonym : Names.Entry := ⟨"saved",("a.thor",1,3),.fileOnly,[]⟩
def useSaved := Use.mk [after,⟨[],[],[synonym]⟩] "saved" none
def redirected (c : Packages.Context) : Origin.Environment :=
  {environment c with definition := fun site =>
    if site == synonym.site then
      ((locate world yes site (useHere [])).map Origin.Definition.alias).getD .declaration
    else .storage}

theorem initializerScope (c) :
    selects world yes (redirected c) atName.atSource useSaved (.original member) ∧
    ¬selects world yes (redirected c) atName.atSource useSaved (.original localVar) := by
  have h : selects world yes (redirected c) atName.atSource useSaved (.original member) :=
    ⟨_,rfl,.follow rfl rfl (.terminal rfl rfl)⟩
  exact ⟨h,fun same => (by decide : Origin.Binding.original member ≠ .original localVar) (unique h same)⟩

-- Make the imported count a procedure. A later, local count cannot
-- donate a replacement group, even if the two signatures agree.
def functions (c : Packages.Context) : Origin.Environment :=
  {redirected c with definition := fun site =>
    if site == synonym.site then (redirected c).definition site else .declaration}

theorem savedCall (c) :
    (∃ t, named world yes (functions c) atName.atSource useSaved t member) ∧
    (¬∃ t, named world yes (functions c) atName.atSource useSaved t localVar) ∧
    (¬∃ t, named world yes (redirected c) atName.atSource useSaved t member) := by
  have good : ∃ t, named world yes (functions c) atName.atSource useSaved t member := by
    exact ⟨_,_,.follow rfl rfl (.terminal rfl rfl),rfl,rfl,rfl⟩
  refine ⟨good,?_,?_⟩
  · obtain ⟨_,one⟩ := good
    rintro ⟨_,two⟩
    exact (by decide : member ≠ localVar) (namedUnique one two).1
  · rintro ⟨_,_,_,known,_⟩
    change Origin.Definition.storage = .declaration at known
    cases known

-- Diagnostics, the signature used by a library and a linked source
-- call all stop at the same missing candidate evidence.
theorem incomplete (c : Sequence.Fold.Context) (r : Request) (gap : r.candidates = none) :
    admitted c r = none ∧ signatureAt c r = none ∧
      ∀ h s, ¬Selected c r h s := by
  have absent : admitted c r = none := by simp [admitted,gap]
  have no : signatureAt c r = none := by simp [signatureAt,absent]
  refine ⟨absent,no,?_⟩
  intro h s selected
  have won := selectedAt selected
  rw [no] at won
  contradiction

theorem badRanking (c : Sequence.Fold.Context) (r : Request)
    (missing : ∀ ps, ¬Eligible c r ps) : admitted c r = none ∧ signatureAt c r = none := by
  cases eq : admitted c r with
  | none => exact ⟨rfl,by simp [signatureAt,eq]⟩
  | some ps => exact (missing ps (admission.mp eq)).elim

def cell : Cell := ⟨(member.site,[]),.native "int",true,false⟩
def live : Resolved.Env Nat :=
  [(slot (localVar.site,[]) false 9,88),(slot cell.key true 0,17)]
theorem activation :
    let shadow : Resolved.Env Nat :=
      [(slot (localVar.site,[("T",⟨"bool",[],[]⟩)]) false 42,77)] ++ live
    Resolved.read shadow (localVar.site,[]) = some 88 ∧
    Resolved.read ((slot (localVar.site,[]) false 43,99)::shadow) (localVar.site,[]) = some 99 ∧
    Resolved.read shadow cell.key = some 17 := ⟨rfl,rfl,rfl⟩

def right := access cell 17
def ordinary : Rules Nat := ⟨false,fun x => if x == atName then some right else none,fun _ => none⟩
def law (c : Packages.Context) : Clause Nat := fun o ins outs f =>
  o = atName ∧ stored world yes (environment c) o.atSource (useHere [before]) cell live ins outs f
def result (write : Bool) : Wiring.Pack := [(cell.type,.place true write)]
def node (write : Bool) := Wiring.Form.atUse atName [] (result write) []
def tree : Node Nat := .apply atName right []

theorem reads (c) : CheckedForm ordinary (law c) (node false) tree := by
  apply CheckedForm.node []
  · exact ⟨rfl,⟨member,(initializer c).1,rfl,rfl⟩,rfl,rfl,17,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩
  · exact ⟨rfl,right,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩
  · exact ⟨rfl,rfl⟩
  · simp

-- The erased signatures agree. Granting write permission is still invalid.
theorem noUpgrade (c) :
    Wiring.types (result false) = Wiring.types (result true) ∧
    ¬CheckedForm ordinary (law c) (node true) tree := by
  refine ⟨rfl,fun ok => ?_⟩
  have rights := (prescribed ok).2.2.2.1
  cases rights

theorem noSubstitute (c) :
    ¬law c atName [] (result false) (access cell 88) := by
  rintro ⟨_,_,_,_,v,read,equal⟩
  have same : some 17 = some v := read
  cases same
  have bad : Control.values [17] = Control.values [88] := equal.2 []
  cases bad

end Production.Standard.General.Source.NameRules.Tests


