import P3GeneralSourcePath
import P3GeneralSourceCursorCases

namespace Production.Standard.General.Source.Raw.Tests
set_option autoImplicit false
set_option maxRecDepth 20000

def observed (src : Option Universe) (indices : List Nat) :=
  (src.bind fun s => Local.name s "/p/s.thor" indices).map (·.site.2.1)

def numberAt (src : Option Universe) (indices : List Nat) := do
  let s ← src
  let .literal (.whole n) ← Local.scalarAt s "/p/s.thor" indices | none
  return n

-- Collection sees x=1. The newly visible local x=7 changes the
-- condition when the body is checked. Neither answer is supplied.
#guard observed branch [1,1,1,0,0,0] == some 50
#guard numberAt branch [1,1,1,2,0,1] == some 7
#guard numberAt branch [1,1,1,3,0,1] == some 7
#guard (observed branch [1,1,1,0,1,0,1]).isNone
#guard (observed branch [1,1,1,1,1]).isNone
#guard observed loop [1,1,1,0,2,0,0,1] == some 40
#guard numberAt loop [1,1,1,1,0,1] == some 5
#guard (numberAt loop [1,1,1,0,2,0,0,1]).isNone
#guard numberAt sample [1,1,1,2,0,1] == some 42
#guard (numberAt sample [1,1,1,1,0,0,1]).isNone

def inner := exampleOf "n :: 3
sink :: proc(n:int) {}
main :: proc() {
  later :: extra + n
  extra :: 4
  { when later == 7 { sink(later + 1) } }
}"
def innerCall := do
  let s ← inner
  let .call c [.exact (.literal (.whole n))] ← Local.operand s "/p/s.thor" [2,1,1,2,1,0] | none
  return (c.head.key.1.2.1, n)
#guard innerCall == some (20,8)
def self := exampleOf "enabled :: true
f :: proc() {
  enabled :: enabled
  when enabled { use(enabled) }
}"
#guard (observed self [1,1,1,2,0,1]).isNone
def localVar := exampleOf "enabled :: true
f :: proc() {
  enabled := false
  when enabled { use(enabled) }
}"
#guard (observed localVar [1,1,1,2,0,1]).isNone

end Production.Standard.General.Source.Raw.Tests
