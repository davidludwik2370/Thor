import P3GeneralSourcePortCases

namespace Production.Standard.General.Source.Raw.Body
set_option autoImplicit false

-- Erasing the static evidence changes only the occurrence list.
-- This compares the entire continuation including its runtime layout,
-- actions, tests, exits, cleanup and graph targets.
theorem scopeErasure {c : Context} (d : Intro c) (body : Piece c) :
    openScope d body =
      (openScope {d with inspected := []} body).map fun p =>
        {p with uses := d.inspected ++ p.uses} := by
  cases d
  simp only [openScope,List.nil_append,List.append_assoc,Bind.bind,Option.map_bind,Option.pure_def,Option.map_some,Function.comp_def]
  rfl

theorem runtimeErasure {s cmd} (r : Routine s cmd) (probes : List Use)
    (only : ∀ u ∈ probes, u.typeOnly) :
    let extra := {r with occurrences := probes ++ r.occurrences}
    extra.uses = r.uses ∧ extra.calls = r.calls ∧ extra.attach = r.attach := by
  have empty : probes.filter (!·.typeOnly) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro u mem
    simp [only u mem]
  exact ⟨by simp [Routine.uses,empty],rfl,rfl⟩

end Production.Standard.General.Source.Raw.Body

namespace Production.Standard.General.Source.Raw.Tests.ExaminedCases
open PartC RequestTests Request ProbeRunCases StoredCases PortCases
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

def ask (call : String) := "ti.result_type_of(" ++ call ++ ")"
def block (call : String) (before := "") :=
  "a:=[42];" ++ before ++ "v:" ++ ask call ++ "=42;if v!=42 || a[0]!=42{spin()}"
def good := "use(read=peek,a=a[:])"
def bad := "use(read=put,a=a[:])"
def slot := "use(read=g,a=a[:])"

-- The same signature and value obligations as the ordinary call.
-- A mutable value has its interface, a fixed alias retains its body.
#guard ok (block good) useReader
#guard ok (block good) useReader "run"
#guard ok (block good) useReader "vet"
#guard loss useReader (block bad) == some ("put","a")
#guard loss useReader (block bad) "run" == some ("put","a")
#guard loss useReader (block bad) "vet" == some ("put","a")
#guard ok (block "use(a[:],peek)") useReader
#guard loss useReader (block "use(a[:],put)") == some ("put","a")
#guard ok (block slot "g:>peek;") useReader
#guard loss useReader (block slot "g:>put;") == some ("g","a")
#guard loss useReader (block slot "g:=peek;") == some ("g","g")
#guard ok (block slot ("g:" ++ arrow ++ "=peek;")) useReader
#guard ok (block slot ("g:" ++ arrow ++ "=nil;")) useReader
#guard loss useReader (block slot ("g:" ++ weakArrow ++ "=nil;")) == some ("g","g")
#guard ok (block slot ("g:" ++ arrow ++ "=nil;")) (useReader.replace arrow weakArrow)

-- A producer supplies its declared results. The type operation
-- never enters an argument or performs a dispatch, even at nil.
def getter (ty : String) := useReader ++ "get::proc()->" ++ ty ++ "{spin();return peek}" ++ "\n"
def getArg := block "use(a[:],get())"
#guard ok getArg (getter arrow)
#guard loss (getter weakArrow) getArg == some ("get()","get")
#guard ok (block "get()(a[:])") (getter arrow)
#guard calls (getter arrow) (block "get()(a[:])") == some []
#guard ok (block "use(a[:],nil)") useReader
def onNil := block "g(a[:])" ("g:" ++ arrow ++ "=nil;")
#guard ok onNil providers
#guard calls providers onNil == some []
#guard ok (block "put(a[:])") providers
def touch := useReader ++ "touch::proc(a:[]int)->[]int{a[0]=1;return a}" ++ "\n"
#guard ok (block "use(touch(a[:]),peek)") touch
#guard ok (block ("plus(" ++ good ++ ")")) useReader
#guard loss useReader (block ("plus(" ++ bad ++ ")")) == some ("put","a")

-- The query may itself provide an element or a callback type.
-- Only the real callback application afterwards runs.
#guard ok ("a:=[42];v:[2]" ++ ask good ++ ";v[0]=42;if v[0]!=42{spin()}") useReader
#guard loss useReader ("a:=[42];v:[2]" ++ ask bad) == some ("put","a")
#guard loss useReader ("a:=[42];v:[]" ++ ask bad) == some ("put","a")
def returned := "a:=[42];f:" ++ ask "take(peek)" ++ "=peek;if f(a=a[:])!=42{spin()}"
#guard ok returned pass
#guard calls pass returned == some [true]
#guard loss pass (returned.replace "take(peek)" "take(put)") == some ("put","a")
#guard ok (block good |>.replace "v:ti.result_type_of" "q::ti.result_type_of;v:q") useReader
#guard ok ("when false{" ++ block bad ++ "}") useReader
#guard loss useReader ("if false{" ++ block bad ++ "}") == some ("put","a")
#guard badAt useReader (block good "ti:=0;") "ti.result_type_of"

-- Static references still count as source uses. They cannot contribute
-- calls to the runtime graph, allocations, stores or cleanup.
def forbidden (src code : String) :=
  (Jobs.error (input src code)).any (·.rule == "attr-unused")
#guard forbidden ("@(unused) " ++ useReader) (block good)
#guard forbidden (useReader.replace "use::" "@(unused) use::") (block good)
def localQuery := "inspect::proc()->int{a:=[42];x:" ++ ask good ++ "=42;return x}" ++ "\n"
def inspectable := useReader ++ localQuery
#guard (edges inspectable).map Prod.fst == some 0
#guard edges inspectable == edges (inspectable.replace (ask good) "int")
#guard ok "if inspect()!=42{spin()}" inspectable
#guard loss (inspectable.replace good bad) "" == some ("put","a")
def allocate := useReader ++ "alloc::proc()->[]int{return make([]int,1)}" ++ "\n"
def freeQuery := "@(no_alloc) inspect::proc()->int{x:" ++
  ask "use(alloc(),peek)" ++ "=42;return x}\n"
#guard ok "if inspect()!=42{spin()}" (allocate ++ freeQuery)

-- A signature mismatch needs positive evidence. A missing name
-- or an unresolved provider must not masquerade as a type error.
#guard badAt useReader (block "use(a[:],true)") "true"
#guard badAt useReader (block "use(read=plus,a=a[:])") "plus"
#guard badAt useReader (block "use(a[:])") (ask "use(a[:])") "call-query"
#guard badAt useReader (block "use(value=a[:],read=peek)")
  (ask "use(value=a[:],read=peek)") "call-query"
#guard openCase useReader (block "use(a[:],missing)")
#guard openCase useReader (block "missing(a[:],peek)")
#guard openCase useReader (block "use(missing(),peek)")
#guard openCase useReader (block "use(a[:],plus)" "plus:=missing();")


end Production.Standard.General.Source.Raw.Tests.ExaminedCases
