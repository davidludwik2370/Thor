import P3GeneralUsing
import P3GeneralControlCases

namespace Production.Standard.General.Names.Using.Tests
open PartC Control.Cases
set_option autoImplicit false

def branch : Step := ⟨key 10,.inl (site 11),true⟩
def leaf : Step := ⟨key 12,.inl (site 13),false⟩
def data : Step := ⟨key 14,.inl (site 15),true⟩
def tree : List Member := [.field "node" branch [.field "leaf" leaf [.field "data" data []]]]

theorem nested :
    (insert [] (key 1,[]) tree).bind (fun group => nearest [group] "data") =
      some (key 1,[branch,leaf,data]) := by cbv

theorem shadow :
    (insert [] (key 1,[]) tree).bind (fun group => nearest [[("data",(key 2,[]))],group] "data") =
      some (key 2,[]) ∧
    insert [("data",(key 2,[]))] (key 1,[]) tree = none ∧
    insert [] (key 1,[]) (tree ++ [.field "data" leaf []]) = none := by
  refine ⟨?_,?_,?_⟩
  · cbv
  · simp [insert,tree,paths]
  · simp [insert,tree,paths]

theorem stopped : (insert [] (key 1,[]) [.field "node" branch []]).bind
    (fun group => nearest [group] "data") = none := by cbv

theorem sameSlot :
    let index : Step := ⟨key 3,.inr 0,false⟩
    insert [] (key 1,[branch]) [.field "x" index [],.field "r" index []] =
      some [("x",(key 1,[branch,index])),("r",(key 1,[branch,index]))] := by cbv

end Production.Standard.General.Names.Using.Tests
