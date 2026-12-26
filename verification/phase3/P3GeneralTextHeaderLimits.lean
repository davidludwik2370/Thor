import P3GeneralTextHeaderCases
import P3GeneralEmbeddedLimits
import P3GeneralTextHeaderProofs

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


-- Unsupported or ill-typed variants get no successful interpretation.
-- The command tests independently check the actual errors and spans.
theorem captionChanges :
    [fieldChange cap_simple "title = \"Ada\"" "title = 4",
     fieldChange cap_simple "count = 3" "title = \"two\"",
     fieldChange cap_pair "v := Names" "v :> Names",
     fieldChange cap_nested "box.item.tag =" "copy.item.tag =",
     fieldChange cap_nested "fmt.println(get(copy)" "fmt.println(get(copy.item)",
     fieldChange cap_pair "v.a = \"changed\"" "v.a = true",
     fieldChange cap_pair "v.a, v.b =" "v.a, v.c =",
     fieldChange cap_length "width :: fn(x: Envelope) -> int { len(x.label) }" "width :: fn(x: Envelope) -> Envelope { x }",
     fieldChange cap_field "{t, 1}" "{1, t}",
     fieldChange cap_field "{t, 1}" "{t}",
     fieldChange cap_mixed "data: []int" "data: []string",
     fieldChange cap_alias "len(v.caption)" "len(v.age)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- These programs run only in the reference machine. The same header
-- can be copied and replaced but its bytes still belong to the original
-- allocation. Require an actual failing access in every case.
theorem captionStale :
    FailsAt (fieldChange cap_borrowed "fmt.println(a.name)\n    delete(msg)" "delete(msg)\n    fmt.println(a.name)")
      ("/p/main.thor",153,172) ∧
    FailsAt (fieldChange cap_borrowed "fmt.println(a.name)\n    delete(msg)" "copy := a\n    delete(msg)\n    fmt.println(copy)")
      ("/p/main.thor",167,184) ∧
    FailsAt (fieldChange cap_dynamic "defer delete(label)\n    x := Entry{label, i}\n    y := x" "x := Entry{label, i}\n    y := x\n    delete(label)")
      ("/p/main.thor",224,238) ∧
    FailsAt (fieldChange cap_borrowed "fmt.println(a.name)\n    delete(msg)" "delete(msg)\n    fmt.println(a.name == \"record 4\")")
      ("/p/main.thor",172,174) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

-- The allocating constructor transfers the fresh label to its caller.
def captionReturn : Files := [("main.thor",include_str "fixtures/caption-return/main.thor")]

theorem captionDelivery : Obligations captionReturn (printed ["Box{label = \"id 4\"}"]) := by
  refine fromFiles (n := 4800) ?_ ?_ ?_ <;> decide +kernel

-- Reversing evaluation, aliasing the inline cells or losing the
-- distinction between a copied string and a copied slice changes output.
theorem captionMutations :
    let agreesWith := fun fs out => confirm api requested host (input fs .build) 4800 = some (printed out)
    ¬agreesWith cap_timing ["L","R","Pair{left = \"L\", right = \"R\"}"] ∧
    ¬agreesWith cap_nested ["Box{title = \"x\", item = Part{tag = \"old\", amount = 19}}",
      "Box{title = \"x\", item = Part{tag = \"old\", amount = 19}}","old 3"] ∧
    ¬agreesWith cap_mixed ["Record{tag = \"other\", ready = true, data = [4, 5, 9]}",
      "Record{tag = \"item\", ready = true, data = [3, 5, 9]}"] := by decide +kernel

end Production.Standard.General.Reference.Surface.Tests
