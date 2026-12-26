import P3GeneralSourceBufferTraceCases

namespace Production.Standard.General.Source.Raw.Tests.GrowthTraceCases
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

open BufferTraceCases

def small := "a~:=make([dynamic]int,2,3);a[0]=42;v:=a[:];"
def full := "a~:=make([dynamic]int,2);a[0]=42;v:=a[:];"
def growth (change : String) := trace (full ++ change ++ ";x:=v[0]")
def same (change : String) := trace (small ++ change ++ ";if v[0]!=42 {spin()}")

-- Observe an old alias through a read, not just through len. An
-- unvisited element or a header-only access cannot cause that read.
#guard same "append(&a,5)" == some ([24],.clean)
#guard same "reserve(&a,3)" == some ([24],.clean)
#guard same "resize(&a,3)" == some ([24],.clean)
#guard same "resize(&a,0)" == some ([24],.clean)
#guard same "clear(&a)" == some ([24],.clean)
#guard same "x:=pop(&a)" == some ([24],.clean)
#guard growth "append(&a,5)" == some ([],.fault "read")
#guard growth "append(&a,5,6)" == some ([],.fault "read")
#guard growth "resize(&a,3)" == some ([],.fault "read")
#guard growth "reserve(&a,3)" == some ([],.fault "read")
#guard trace (full ++ "reserve(&a,3);v[0]=7") == some ([],.fault "write")
#guard trace (full ++ "resize(&a,4);n:=len(v);if n!=2 {spin()}") == some ([32],.clean)
#guard trace (full ++ "append(&a,1);if a[0]!=42 || len(a)!=3 {spin()}") == some ([64],.clean)
#guard trace (full ++ "append(&a,1,2);if a[0]!=42 || len(a)!=4 {spin()}") == some ([96],.clean)
#guard trace (full ++ "append(&a,v[0]);if a[2]!=42 {spin()}") == some ([64],.clean)
#guard trace (full ++ "append(&a,..v)") == some ([],.fault "read")
#guard trace (full ++ "append(&a,..v[:0])") == some ([16],.clean)
#guard trace (full ++ "append(&a,..a[:])") == some ([],.fault "read")
#guard trace (full ++ "defer v[0]=0;resize(&a,4)") == some ([],.fault "write")
#guard trace (full ++ "for x in a {append(&a,4)}") == some ([],.fault "read")
#guard trace (full ++ "for x in a {append(&a,4);break}") == some ([64],.clean)
#guard trace (full ++ "for &x in a {append(&a,4);x=9;break}") == some ([],.fault "write")
#guard trace (full ++ "b:=a;reserve(&a,5);x:=b[0]") == some ([],.fault "read")
#guard trace (full ++ "b:=a;reserve(&a,5);if cap(b)!=2 {spin()}") == some ([40],.clean)
#guard trace "a:=make([dynamic]int,2);defer delete(a);reserve(&a,5)" == some ([40],.clean)
#guard trace "a:=make([dynamic]int,2);copyOf:=a;delete(a);delete(copyOf)" == some ([16],.fault "release")
#guard trace "a~:=make([dynamic]int);x:=pop(&a)" ==
  some ([],.trapped "pop of empty dynamic array" 0)
#guard trace "n:=-1;a~:=make([dynamic]int,n)" ==
  some ([],.trapped "Invalid dynamic array parameters for make" 0)
#guard trace "n:=2;a~:=make([dynamic]int,n,1)" ==
  some ([],.trapped "Invalid dynamic array parameters for make" 0)
#guard trace "a~:=make([dynamic]int,1,5);i:=1;x:=a[i]" == some ([],.trapped "bounds" 1)
#guard trace (full ++ "reserve(&a,3);x:=v[0]") "" "vet" == some ([],.fault "read")
#guard trace (full ++ "reserve(&a,3);x:=v[0]") "" "run" ["-disable-assert","-no-bounds-check","-o:speed"] ==
  some ([],.fault "read")

end Production.Standard.General.Source.Raw.Tests.GrowthTraceCases
