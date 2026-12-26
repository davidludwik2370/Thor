import P3GeneralPlaceUse
import P3GeneralNameRuleCases

namespace Production.Standard.General.Source.PlaceUse.Tests
open PartC Control History.SourcePlace History.SourcePlace.Inline
open NameRules.Tests (cell atName)
set_option autoImplicit false
set_option maxRecDepth 6000

def frame (n : Nat) := slot cell.key false n
def word : Representation Ground := ⟨.native "int","int",8⟩
def place (n : Nat) (locked : Bool) : Location :=
  ⟨.leaf word 8,⟨⟨frame n,[],⟨⟨⟨4,n,0⟩,8,true,some 7⟩,rfl⟩,
    fun _ => if locked then some atName.atSource else none⟩,7,[]⟩⟩
def entry (n : Nat) : Slot × Data Nat := (frame n,.inl (place n true))

-- The nearest specialized slot wins. Reusing another activation's
-- address, widening rights, or retagging equal-width bytes must fail.
theorem activation :
    current [entry 2,entry 1] cell = some (place 2 true) ∧
    current [(frame 2,.inl (place 1 true)),entry 1] cell = none ∧
    current [(frame 2,.inr 0),entry 1] cell = none ∧
    current [entry 2] {cell with writable := true} = none ∧
    current [entry 2] {cell with type := .native "u64"} = none := by
  simp [current,entry,frame,place,cell,writable,Location.origin,
    History.SourcePlace.route,slot,Inline.Form.format,word,guard]

-- The lexical binding, the equation and the read all refer to the same
-- slot. Its address is obtained without evaluating the load.
theorem capturedName (c : Packages.Context) (cmd : Argv.Command) :
    let cells := fun _ : Occurrence => some cell
    let env := [entry 2,entry 1]
    let f := NameRules.access cell (Sum.inl (place 2 true) : Data Nat)
    Equations.agrees cmd (binding cells env) atName [] (NameRules.Tests.result false) f ∧
    f.operation [] = values [.inl (place 2 true)] ∧
    load (NameRules.Tests.result false) (place 2 true) atName.atSource
        (fun _ => skip (α := Nat)) =
      some (Calls.emit (fetch (place 2 true).value atName.atSource (fun _ => skip))) := by
  intro cells env f
  have ok : NameRules.stored NameRules.Tests.world Sequence.Fold.Catalog.Tests.yes
      (NameRules.Tests.environment c) atName.atSource
      (NameRules.Tests.useHere [NameRules.Tests.before]) cell env [] (NameRules.Tests.result false) f :=
    ⟨⟨_,(NameRules.Tests.initializer c).1,rfl,rfl⟩,rfl,rfl,_,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩
  obtain ⟨agreement,returned,_⟩ := captured (cmd := cmd) (cells := cells)
    (o := atName) rfl rfl ok activation.1
  refine ⟨agreement,returned,?_⟩
  simp [load,permits,NameRules.Tests.result,place,cell,writable,Inline.Form.format,word]

def port (addr write : Bool) : Wiring.Pack := [(word.source,.place addr write)]

theorem rights :
    permits (port true false) (place 2 true) .read = true ∧
    permits (port true false) (place 2 true) .write = false ∧
    permits (port true true) (place 2 true) .write = false ∧
    permits (port false true) (place 2 false) .write = true ∧
    permits (port false true) (place 2 false) .mutableAddress = false ∧
    permits (port true true) (place 2 false) .mutableAddress = true ∧
    permits [(word.source,.value)] (place 2 false) .read = false ∧
    permits [(word.source,.place true true),(word.source,.value)] (place 2 false) .read = false := by
  simp [permits,port,place,Inline.Form.format,writable]

theorem forbidden (v : Stored (place 2 true).form.format.repr) :
    address (port false true) (place 2 false) (frame 3) = none ∧
    store (port true true) (place 2 true) atName.atSource v (skip (α := Nat)) = none ∧
    load [(.native "u64",.place true false)] (place 2 true) atName.atSource
      (fun _ => skip (α := Nat)) = none := by
  simp [address,store,load,permits,port,place,writable,Inline.Form.format,word,guard]

end Production.Standard.General.Source.PlaceUse.Tests
