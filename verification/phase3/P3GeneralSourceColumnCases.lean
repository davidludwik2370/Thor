import P3GeneralSourceImportCases
import P3GeneralSourceExitCases

namespace Production.Standard.General.Source.Raw.Tests.ColumnCases
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

def init := "a:=[1,2,3];b:=[7,8];"
def named := init ++ "z:=soa_zip(x=a[:],y=b[:]);"
def pos := init ++ "z:=soa_zip(a[:],b[:]);"
def test (s : String) (src := "") (cmd := "run") := ok src s cmd

-- Observe the full action and termination, not just operand recognition.
#guard test (named ++ "if len(z)!=2 || len(z.x)!=2 || z.y[1]!=8{spin()}")
#guard test (pos ++ "if z._0[0]!=1 || z._1[-2]!=7{spin()}") "" "build"
#guard test (init ++ "if len(soa_zip(a[:],b[:]))!=2{spin()}") "" "vet"
#guard test (init ++ "if soa_zip(x=a[:]).x[-1]!=3{spin()}")
#guard test (init ++ "z:=soa_zip(a[1:],b[0:0]);if len(z)!=0 || len(z._0)!=0{spin()}")
#guard test (init ++ "z:=soa_zip(b[1:],a[:]);if z._0[0]!=8 || len(z._1)!=1{spin()}")
#guard test (init ++ "i,z,k:=1,soa_zip(a[:],b[:]),3;if i+z._1[0]+k!=11{spin()}")
#guard test (init ++ "c:=[true,false];z:=soa_zip(a[:],c[:]);if len(z)!=2 || !z._1[0]{spin()}")
#guard test (init ++ "z:=soa_zip(a[:],b[:],a[1:2]);if len(z)!=1 || z._2[0]!=2{spin()}")

-- Views follow the original data even through copies, argument
-- passing, repeated inputs, reslicing and additional zip operations.
def writer := "put::proc(x:[]int){x[0]=9}"
#guard test (named ++ "z.x[0]=42;if a[0]!=42{spin()}")
#guard test (named ++ "put(z.x);if a[0]!=9{spin()}") writer
#guard test (named ++ "t:=z;t.x[0]=9;if z.x[0]!=9{spin()}")
#guard test (named ++ "w:=soa_zip(z.x,z.y);w._1[-1]=9;if b[1]!=9{spin()}")
#guard test (init ++ "z:=soa_zip(a[:],a[:]);z._1[0]=42;if z._0[0]!=42{spin()}")
#guard test (pos ++ "x:=z._0;x[1]=42;if z._0[1]!=42{spin()}")
#guard test (named ++ "z.x[1:][0]=9;if a[1]!=9{spin()}")
#guard test (named ++ "a[0]=42;if z.x[0]!=42{spin()}")
#guard test (init ++ "x:=a[:];z:=soa_zip(x);x=b[:];if len(z)!=3 || z._0[0]!=1{spin()}")

-- Index bounds and lifetime belong to the specific captured column.
def mixed := init ++ "c:>[3,4];z:=soa_zip(a[:],c[:]);"
#guard test (mixed ++ "z._0[1]=9;if a[1]!=9 || z._1[1]!=4{spin()}")
#guard Optionals.restricted "" (mixed ++ "z._1[1]=9")
#guard Optionals.restricted writer (mixed ++ "put(z._1)")
#guard Optionals.restricted "" (init ++ "z:>soa_zip(a[:],b[:]);z._0[0]=2")
#guard Optionals.restricted "" (pos ++ "v:>z;v._1[0]=9")
#guard Optionals.gap "" (named ++ "delete(z.x)")
#guard Optionals.gap "" (named ++ "z.q[0]=1")
#guard Optionals.gap "" (named ++ "x:=z._0")
#guard Optionals.gap "" (pos ++ "x:=z.x")
#guard Optionals.gap "" "z:=soa_zip()"
#guard Optionals.gap "" (init ++ "z:=soa_zip(x=a[:],x=b[:])")
#guard Optionals.gap "" (init ++ "z:=soa_zip(x=a[:],b[:])")
#guard Optionals.gap "" (init ++ "z:=soa_zip(x=a[:],_=b[:])")
#guard Optionals.gap "" (init ++ "z:=soa_zip(x=1,y=b[:])")
#guard Optionals.gap "" (init ++ "z:=soa_zip(a,b)")

def bounds (pre term : String) (suffixText := "") :=
  crashed (Optionals.sample "" (pre ++ term ++ suffixText)) == some (whereAt ("\nmain :: proc() {" ++ pre) term,"bounds")
#guard bounds (named ++ "n:=2;v:=") "z.x[n]"
#guard bounds (pos ++ "n:=-3;v:=") "z._0[n]"

-- Returning a projected argument preserves that one argument's
-- origin. A column into a departing local cannot take this route.
def borrowArg := "borrow::proc(a,b:[]int)->[]int{z:=soa_zip(x=a,y=b);return z.x}"
def borrowLocal := "borrow::proc()->[]int{a:=[1,2];z:=soa_zip(x=a[:]);return z.x}"
def lastField := "read::proc(a,b:[]int)->int{z:=soa_zip(x=a,y=b);return z[-1].x}"
#guard test (init ++ "v:=borrow(a[:],b[:]);v[0]=42;if a[0]!=42 || len(v)!=2{spin()}") borrowArg
#guard test (init ++ "if read(a[:],b[:])!=2{spin()}") lastField
#guard Optionals.gap borrowLocal "v:=borrow()"
#guard Optionals.restricted borrowArg "a:>[1,2];b:=[9];v:=borrow(a[:],b[:]);v[0]=9"
#guard test "a:>[1,2];b:=[9];v:=borrow(b[:],a[:]);v[0]=1;if b[0]!=1{spin()}" borrowArg

-- Do not lend a place or an owner for the descriptor itself.
#guard Optionals.gap "" (named ++ "z.x=a[:]")
#guard Optionals.gap "" (pos ++ "z=soa_zip(b[:],a[:])")
#guard Optionals.gap "" (named ++ "for &r in z {r.x=9}")

-- Actual collection source determines whether the name is the alias.
def installed (uses body : String) (cmd := "run") (custom := false) :=
  let lib := if custom then "zip::proc(x:[]int)->int{return 42}" else "zip::soa_zip"
  ImportCases.installedWith lib uses body cmd custom
def call := init ++ "z:=zip(x=a[:],y=b[:]);if len(z)!=2{spin()}"
def qualifier := init ++ "z:=basic.zip(a[:],b[:]);if z._0[1]!=2{spin()}"
def decl := "package numbers\nzip::soa_zip\n"

#guard installed ImportCases.basic call
#guard installed "import _ \"thor:basic\" / zip" call "build"
#guard installed "import \"thor:basic\"" qualifier "vet"
#guard !installed ImportCases.basic call "run" true
#guard installed ImportCases.basic (init ++ "if zip(a[:])!=42{spin()}") "run" true
#guard ImportCases.good "import c \"calc\"\nz1::c.zip\nzip::z1" call "run" decl
#guard ImportCases.good "import _ \"calc\" / zip" call "run" decl
#guard Optionals.gap "zip::myzip\nmyzip::zip" call
#guard Optionals.gap "zip:=soa_zip" call
#guard Optionals.gap "zip::soa_zip\nsoa_zip::1" call
#guard Optionals.gap "" (init ++ "soa_zip:=1;z:=soa_zip(a[:],b[:])")
#guard test (init ++ "if soa_zip(a[:],b[:])!=42{spin()}") "soa_zip::proc(x,y:[]int)->int{return 42}"

-- Direct field projections are places. Binding a row copies its
-- elements. Range iteration takes each copy when that row is visited.
#guard test (named ++ "if z[0].x!=1 || z[-1].y!=8{spin()}")
#guard test (named ++ "z[-1].x=42;if a[1]!=42{spin()}")
#guard test (named ++ "r:=z[1];a[1]=9;if r.x!=2 || r.y!=8{spin()}")
#guard test (named ++ "r:>z[-1];if r.x!=2 || r.y!=8{spin()}")
#guard test (mixed ++ "z[0]._0=9;if a[0]!=9{spin()}")
#guard Optionals.restricted "" (mixed ++ "z[0]._1=9")
#guard bounds (named ++ "n:=2;v:=") "z[n]"
#guard bounds (named ++ "n:=-3;v:=") "z[n]" ".x"
#guard test (named ++ "sum:=0;for r in z{sum+=r.x+r.y};if sum!=18{spin()}")
#guard test (pos ++ "sum:=0;for r,(i:int) in z{sum+=r._0+i};if sum!=4{spin()}") "" "vet"
#guard test (named ++ "sum:=0;for r,i in z{a[1]=9;sum+=r.x};if sum!=10{spin()}") "" "build"
#guard test (named ++ "sum:=0;for r in z{a[0]=9;sum+=r.x;break};if sum!=1{spin()}")
#guard test (named ++ "sum:=0;for _,i in z{sum+=i};if sum!=1{spin()}")
#guard test (init ++ "for r in soa_zip(a[:],b[:0]){spin()}")
#guard test (init ++ "sum:=0;for r in soa_zip(a[:],b[:]){sum+=r._1};if sum!=15{spin()}")
#guard Optionals.gap "" (named ++ "for r in z{r.x=2}")

def events := "mark::proc(x:[]int,n:int)->[]int{x[0]=10*x[0]+n;return x}
index::proc(x:[]int)->int{x[0]=10*x[0]+3;return 1}"
def trace := "a:=[0,9];z:=soa_zip(y=mark(a[:],1),x=mark(a[:],2));"
#guard test (trace ++ "if a[0]!=12 || z.x[0]!=12{spin()}") events
#guard test (trace ++ "z[index(a[:])].x=7;if a[0]!=123 || a[1]!=7{spin()}") events
#guard test "a:=[0,9];n:=len(soa_zip(mark(a[:],1),mark(a[:],2)));if n!=2 || a[0]!=12{spin()}" events
#guard test "a:=[0,9];for r in soa_zip(mark(a[:],1),mark(a[:],2)){};if a[0]!=12{spin()}" events

end Production.Standard.General.Source.Raw.Tests.ColumnCases
