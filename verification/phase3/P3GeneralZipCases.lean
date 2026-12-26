import P3GeneralZip
import P3GeneralControlCases

namespace Production.Standard.General.Services.Zip.Tests
open PartC Control.Cases Lifetime
set_option autoImplicit false

theorem names :
    bind (some ["x","y"]) [(some "y",20),(some "x",10)] = some [("x",10),("y",20)] ∧
    bind none [(none,10),(none,20)] = some [("_0",10),("_1",20)] ∧
    bind none [(some "_",10)] = none ∧
    bind none [(some "x",10),(none,20)] = none ∧
    bind none [(some "x",10),(some "x",20)] = none ∧
    bind (some ["x","y"]) [(some "x",10),(some "z",20)] = none := by decide

def home := slot (key 5) false 8
def col (id count : Nat) (writable : Bool) : Column :=
  ⟨.native "int",count,8,some ⟨slot (key id) false 2,[],
    ⟨⟨id,2,8⟩,count*8,writable,some 1⟩,some 7,[]⟩⟩
def row := [("x",Ground.native "int"),("y",.native "int")]
def args := [(some "y",col 2 2 false),(some "x",col 1 3 true)]
def loan (id : Nat) (write : Bool) : Column :=
  ⟨.native "int",2,8,some ⟨home,[],⟨⟨id,2,8⟩,16,write,none⟩,some 7,[slot (key id) false 2]⟩⟩

theorem exact : view home (some row) args [("x",loan 1 true),("y",loan 2 false)] := by
  refine ⟨[("x",col 1 3 true),("y",col 2 2 false)],("x",col 1 3 true),[("y",col 2 2 false)],
    ?_,rfl,?_,?_⟩
  · cbv
  · intro fs same
    cases same
    rfl
  · cbv

theorem noSwap : ¬view home (some row) args [("x",loan 2 false),("y",loan 1 true)] := by
  rintro ⟨initial,first,rest,found,parts,_,swapped⟩
  have resolved : Zip.bind ((some row).map (List.map Prod.fst)) args =
      some [("x",col 1 3 true),("y",col 2 2 false)] := by cbv
  cases Option.some.inj (found.symm.trans resolved)
  cases parts
  cbv at swapped
  cases swapped

theorem empty : narrow home 0 ⟨.native "int",0,8,none⟩ = some ⟨.native "int",0,8,none⟩ ∧
    narrow home 3 (col 1 2 true) = none := by cbv

end Production.Standard.General.Services.Zip.Tests
