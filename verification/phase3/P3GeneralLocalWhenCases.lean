import P3GeneralLocalWhen
import P3GeneralCatalogCases
import P3GeneralNameRuleCases

namespace Production.Standard.General.Source.Sequence.Fold.LocalWhen.Tests
open PartC Catalog.Tests NameRules.Tests
set_option autoImplicit false

def firstKey : Callee := (("a.thor",12,13),[])
def installed : Catalog.Answers := fun k => if k == firstKey then some true else yes k
def next : Callee := (("a.thor",31,34),[])
def layout : Layout := ⟨[],[firstKey,next],[⟨[([firstKey],true)],localVar⟩]⟩
def based (b : Catalog.Block) :=
  Catalog.resolve world yes (inside (useAt "count") b)

-- The first guard sees the imported count. Its chosen declaration is
-- visible to a later guard and to the statement pass of the first one.
theorem twoPoints :
    (collecting layout installed firstKey).bind based = some member ∧
    (collecting layout installed next).bind based = some localVar ∧
    (statements layout installed [] []).bind based = some localVar ∧
    (collecting layout installed firstKey).bind based ≠ (statements layout installed [] []).bind based := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change some member ≠ some localVar
  decide

-- A constant outside every conditional is already visible. Variables
-- enter only as the statement cursor advances past their declaration.
theorem ordinary :
    let direct := {layout with constants := [⟨[],localVar⟩]}
    let vars := {layout with constants := []}
    (collecting direct installed firstKey).bind based = some localVar ∧
    (collecting vars installed firstKey).bind based = some member ∧
    (statements vars installed [] [localVar]).bind based = some member ∧
    (statements vars installed [localVar] []).bind based = some localVar := ⟨rfl,rfl,rfl,rfl⟩

theorem missing :
    statements layout (fun _ => none) [] [] = none ∧
    collecting layout installed (("bad",0,0),[]) = none ∧
    (statements layout (fun _ => some false) [] []).bind based = some member ∧
    (statements layout installed [] [localVar]).bind based = none := ⟨rfl,rfl,rfl,rfl⟩

-- The local name reaches the usual constant ledger. Reading the outer
-- declaration's value (or a future initializer) would give a false proof.
def ledger : Prerequisites.Ledger Nat :=
  ⟨[(member.site,[]),firstKey,(localVar.site,[]),next],fun k =>
    if k == firstKey then .guard true else if k.1 == localVar.site then .value 7 else .value 1⟩

def get (key : Callee) (n : Nat) :=
  (collecting layout (Prerequisites.final ledger) key).bind fun b =>
    Prerequisites.read world ledger n (.named (inside (useAt "count") b) [])

theorem prior :
    get firstKey 1 = some (.answer (.value 1)) ∧
    get next 2 = none ∧
    get next 3 = some (.answer (.value 7)) := ⟨rfl,rfl,rfl⟩

end Production.Standard.General.Source.Sequence.Fold.LocalWhen.Tests
