import P3GeneralSurfaceCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Resolved.Core
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000

-- These programs cannot receive a positive source witness. A reader
-- miss is not itself a diagnostic or a determination of invalidity.
theorem incompatibleCalls :
    ([
      [("main.thor","package main\nimport \"core:fmt\"\npick :: fn(a: $T, b:T) -> T { b }\nmain :: proc(){ fmt.println(pick(1,true)) }\n")],
      [("main.thor","package main\nimport \"core:fmt\"\nid :: fn(x: $T) -> T { x }\nmain :: proc(){ cb: fn(int) -> bool = id; fmt.println(cb(2)) }\n")],
      [("main.thor","package main\nimport \"core:fmt\"\nf :: proc(x: int) -> int {return x}\nmain :: proc(){ cb: fn(int) -> int = f; fmt.println(cb(1)) }\n")],
      [("main.thor","package main\nimport \"core:fmt\"\nf :: fn(x:int) -> int { x+1 }\nmain :: proc(){ cb :> f; cb=f; fmt.println(cb(1)) }\n")],
      [("main.thor","package main\nimport \"core:fmt\"\nf :: fn(x:int) -> int {x}\nmain :: proc(){ cb := f; fmt.println(cb(true)) }\n")],
      [("main.thor","package main\nimport \"core:fmt\"\nf :: fn(x:int) -> int {x}\nmain :: proc(){ cb := f; fmt.println(cb()) }\n")],
      [("main.thor","package main\nimport \"core:fmt\"\nf :: fn(x:int) -> int { x }\ng :: fn(b:bool) -> bool { b }\nmain :: proc(){ cb:=f; if false {cb=g};fmt.println(cb(1)) }\n")],
      [("main.thor","package main\nimport \"core:fmt\"\nf :: fn(x:int) -> int { x }\nmain :: proc(){ cb: fn(int,int)->int = f; fmt.println(cb(1,2)) }\n")],
      [("main.thor","package main\nimport \"core:fmt\"\nf :: fn(x:$T,y:$T) -> T {x}\nmain :: proc(){ fmt.println(f(4,1)) }\n")],
      [("main.thor","package main\nimport \"core:fmt\"\nf :: fn(x:$T) -> T { x }\nmain :: proc(){ fmt.println(f(1,2)) }\n")],
      [("main.thor","package main\nimport \"core:fmt\"\nhidden :: fn(x: int) -> int {missing}\nmain :: proc(){ cb := hidden; fmt.println(1) }\n")],
      [("main.thor","package main\nimport \"core:fmt\"\nOp :: fn(int) -> bool\nAlias :: Op\ninvoke :: fn(f: Alias) -> int { f(1) }\nmain :: proc() { fmt.println(1) }\n")],
      [("main.thor","package main\nimport \"core:fmt\"\nread :: fn(x:int,f:proc(int)->int) -> int {f(x)}\nmain :: proc(){fmt.println(1)}\n")]]).all
      (fun fs => (openMain fs).isNone) := by
  decide +kernel

-- Nil has its own ordinal. Never wrap an unknown key to nil, accept
-- the wrong width, or load an index outside the current table.
theorem missingKey :
    (Targets.encode [] (some (("f",1,2),[]))).isNone ∧
    Targets.decode [] ⟨"callback",List.replicate 8 0,[]⟩ = some none ∧
    Targets.decode [] ⟨"callback",1 :: List.replicate 7 0,[]⟩ = none ∧
    Targets.decode [] ⟨"callback",[],[]⟩ = none ∧
    Targets.decode [] ⟨"int",List.replicate 8 0,[]⟩ = none := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
