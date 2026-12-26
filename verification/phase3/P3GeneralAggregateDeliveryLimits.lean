import P3GeneralAggregateDeliveryCases
import P3GeneralEmbeddedLimits

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000

-- Invalid declarations have no successful source reading. Independent
-- command tests check error kinds and spans, including the untaken arm.
theorem invalidDelivery :
    [fieldChange rc_plain
       "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }\nmain :: proc() {\n    x := wrap(4)"
       "wrap :: fn(s: string) -> Box { return Box{s} }\nmain :: proc() {\n    x := wrap(\"hi\")",
     fieldChange rc_plain
       "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }"
       "wrap :: fn(i: int) -> Box { return Box{\"literal\"} }",
     fieldChange rc_pair
       "pair :: fn(i: int) -> Pair { return Pair{second=f\"b{i}\", count=i, first=f\"a{i}\"} }"
       "pair :: fn(i: int) -> Pair { x := f\"n={i}\"; y := f\"m={i}\"; return {x,x,i} }",
     fieldChange rc_plain
       "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }"
       "wrap :: fn(i: int) -> Box { x := f\"n={i}\"; return {f\"m={i}\"} }",
     fieldChange rc_plain
       "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }"
       "wrap :: fn(i: int) -> Box { x := f\"n={i}\"; delete(x); return {x} }",
     fieldChange rc_plain
       "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }"
       "wrap :: fn(i: int) -> Box { x := f\"n={i}\"; defer delete(x); return {x} }",
     fieldChange rc_plain
       "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }"
       "wrap :: fn(i: int) -> Box { x ~:= f\"n={i}\"; return {x} }",
     fieldChange rc_plain
       "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }"
       "wrap :: fn(i: int) -> Box { if i == 4 { return {f\"ok {i}\"} }; return {\"borrowed\"} }",
     fieldChange rc_plain
       "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }\nmain :: proc() {\n    x := wrap(4)"
       "wrap :: fn(x: Box) -> Box { return x }\nmain :: proc() {\n    x := wrap(Box{\"hi\"})",
     fieldChange rc_plain
       "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }\nmain :: proc() {\n    x := wrap(4)\n    defer delete(x.label)\n    fmt.println(x)"
       "Env :: struct { item: Box }\nwrap :: fn(x: Box) -> Env { return Env{x} }\nmain :: proc() {\n    e := wrap(Box{\"hi\"})\n    fmt.println(e)",
     fieldChange rc_both
       "build :: fn(n: int) -> Bag { return Bag{make([]int,n),f\"len {n}\"} }\nmain :: proc() {\n    b := build(2)\n    defer delete(b.nums)\n    defer delete(b.title)\n    fmt.println(b)"
       "build :: fn(n: int, v: []int) -> Bag { return Bag{v,f\"n={n}\"} }\nmain :: proc() {\n    xs := [2,3]\n    x := build(2,xs[:])\n    fmt.println(x)",
     fieldChange rc_mixed
       "build :: fn(n: int) -> Bag { xs := make([]int, n); xs[0] = n; return Bag{xs,f\"len {n}\"} }\nmain :: proc() {\n    b := build(2)\n    defer delete(b.nums)\n    defer delete(b.title)\n    fmt.println(b)"
       "build :: fn(n: int) -> Bag { xs := make([]int,n); return Bag{xs[1:],f\"n={n}\"} }\nmain :: proc() {\n    x := build(2)\n    fmt.println(x)",
     fieldChange rc_plain
       "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }\nmain :: proc() {\n    x := wrap(4)"
       "wrap :: fn(i: int) -> Box { return {\"borrowed\"} }\nother :: fn(n: int) -> Box { return wrap(n) }\nmain :: proc() {\n    x := other(4)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- Only the reference machine runs the altered programs below. Require
-- a reachable failure at the actual access, including late cleanups.
theorem repeatedDeletion :
    FailsAt (fieldChange rc_alias "defer delete(y.label)" "defer delete(y.label)\n    defer delete(x.label)")
      ("/p/main.thor",170,185) ∧
    FailsAt (fieldChange rc_alias "defer delete(y.label)" "delete(y.label)")
      ("/p/main.thor",184,213) ∧
    FailsAt (fieldChange rc_plain "defer delete(x.label)" "delete(x.label)")
      ("/p/main.thor",170,184) ∧
    FailsAt (fieldChange rc_nested "defer delete(e.data.label)" "delete(e.data.label)")
      ("/p/main.thor",283,297) ∧
    FailsAt (fieldChange rc_late "x = wrap(8)" "x = x")
      ("/p/main.thor",208,222) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

theorem projectedAfterRelease :
    FailsAt (fieldChange rc_slice "defer delete(b.nums)" "delete(b.nums)")
      ("/p/main.thor",178,187) ∧
    FailsAt (fieldChange rc_mixed "defer delete(b.nums)" "delete(b.nums)")
      ("/p/main.thor",250,264) ∧
    FailsAt (fieldChange rc_sharerows "defer delete(t.a)" "delete(t.b)")
      ("/p/main.thor",200,206) ∧
    FailsAt (fieldChange rc_proc "return Box{f\"id {i}\"}" "return Box{\"static\"}")
      ("/p/main.thor",160,175) ∧
    FailsAt (fieldChange rc_slice "b := heading(2)" "xs := make([]int,3)\n    b := Row{xs[1:]}")
      ("/p/main.thor",190,204) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

theorem releasedThroughAlias :
    FailsAt (fieldChange rc_rebind "defer delete(b.label)" "defer delete(s)\n    defer delete(b.label)")
      ("/p/main.thor",124,133) ∧
    FailsAt (fieldChange rc_localrows "defer delete(t.a)" "delete(t.a)")
      ("/p/main.thor",232,238) ∧
    FailsAt (fieldChange rc_duo "defer delete(p.second)" "defer delete(p.first)")
      ("/p/main.thor",197,212) ∧
    FailsAt (fieldChange rc_branch "defer delete(x.label)" "defer delete(x.label)\n    delete(x.label)")
      ("/p/main.thor",231,245) ∧
    FailsAt (fieldChange rc_strlocal "x := Box{f\"id {4}\"}" "s := f\"id {4}\"\n    x := Box{s}\n    delete(s)")
      ("/p/main.thor",159,173) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

-- Either copying every ordinary header or sharing every pure result
-- would predict one of these observably wrong values.
theorem storageMutations :
    let agreesWith := fun fs out => confirm api requested host (input fs .build) 4800 = some (printed out)
    ¬agreesWith rc_sharerows ["Rows{a = [9, 0], b = [0, 0]}"] ∧
    ¬agreesWith rc_tworows ["Rows{a = [9, 0], b = [9, 0]}"] ∧
    ¬agreesWith rc_localrows ["Rows{a = [9, 0], b = [9, 0]}"] ∧
    ¬agreesWith rc_late ["Box{label = \"id 2\"}"] := by decide +kernel

end Production.Standard.General.Reference.Surface.Tests
