import P3GeneralListBinding
import P3GeneralRowListCases

namespace Production.Standard.General.Resolved.Core.Transfer.Lists.Descriptor.Tests
open PartC Control Contracts.Rows Transfer.Tests Lists.Tests
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def home := General.slot (other,[]) false 3
def here : Place := (home,[.field input,.item 1])
def refArg : Operand Bool := .other (.inl ⟨here,true⟩)
def payload : Operand Bool := .payload start.1

def sample (atCall : Nat) (positions : List (List Nat)) (parts : List (List (Operand Bool)))
    (name : String := "push") : Option Pair := do
  let p ← Packages.RowExample.atName name
  let [d] := p.obligations | none
  enter p d [] atCall positions parts []

theorem forwarded :
    address home here.2 (fun _ => none) = some ⟨here,true⟩ ∧
    sample 4 [[0],[1]] [[refArg],[payload]] = some ⟨start.1,here⟩ ∧
    sample 5 [[1],[0]] [[payload],[refArg]] = some ⟨start.1,here⟩ ∧
    sample 6 [[1,0]] [[payload,refArg]] = some ⟨start.1,here⟩ :=
  by decide +kernel

theorem blocked :
    address home here.2 (fun _ => some other) = some ⟨here,false⟩ ∧
    address home [.backing,.item 0] (fun _ => none) = none ∧
    sample 4 [[0],[1]] [[.other (.inl ⟨here,false⟩)],[payload]] = none ∧
    sample 4 [[0],[1]] [[.other (.inl ⟨(home,[.backing]),true⟩)],[payload]] = none ∧
    sample 4 [[0],[1]] [[.target whereTo],[payload]] = none ∧
    sample 4 [[0],[1]] [[payload],[refArg]] = none ∧
    sample 4 [[1],[1]] [[payload],[refArg]] = none ∧
    sample 4 [[0],[1],[2]] [[refArg],[payload],[.other (.inr true)]] "put" = none :=
  by decide +kernel

def cells : Store := put (fun _ => none) here blank

theorem scope :
    read blank.heap cells here = some blank ∧
    (read blank.heap cells (General.slot (other,[]) false 4,here.2)).isSome = false ∧
    (read blank.heap cells (home,[.item 1])).isSome = false ∧
    (read blank.heap cells (home,[.field input,.item 2])).isSome = false :=
  ⟨reread _ _ (initial _),by decide +kernel,by decide +kernel,by decide +kernel⟩

-- Validate the actual caller view for both exits of push, including
-- a second alias captured when the list was empty.
def observed (reply : Option Nat) := do
  let args ← sample 4 [[1],[0]] [[payload],[refArg]]
  let alias ← sample 5 [[0],[1]] [[refArg],[payload]]
  let s ← read blank.heap cells args.place
  let (ok,k) ← attempt s args.owner reply
  let after := put cells args.place k
  let seen ← read k.heap after alias.place
  return (ok,seen.outer,seen.rows,seen.block.references,Flow.endable k.heap args.owner,
    (read (retire k.heap grant.base) after alias.place).isSome)

theorem visible :
    observed none = some (false,none,[],[],true,true) ∧
    observed (some 53) =
      some (true,some grant,[Flow.successor start.1 7],[(0,start.1.base)],false,false) :=
  by decide +kernel

-- A full one-row list changes allocation on growth even if the
-- allocator selects the same numeric address. A stale descriptor
-- cannot be revived by that coincidence.
def move (reply : Option Nat) := do
  let first ← physical start.1
  let (old,h₁) := claim start.2 53 0 first
  let (next,h₂) := claim h₁ 77 5 (Pilot.encode 9)
  let before := put cells here ⟨h₂,some old,first,[start.1]⟩
  let s ← read h₂ before here
  let (ok,k) ← attempt s next reply
  let after := put before here k
  let view ← read k.heap after here
  let cur ← view.outer
  return (ok,cur.base == old.base,(read k.heap before here).isSome,
    view.rows.length,view.block.references,Flow.endable k.heap next)

theorem moved :
    move none = some (false,true,true,1,[(0,start.1.base)],true) ∧
    move (some 53) =
      some (true,false,false,2,[(0,start.1.base),(16,⟨77,3,0⟩)],false) :=
  by decide +kernel

end Production.Standard.General.Resolved.Core.Transfer.Lists.Descriptor.Tests
