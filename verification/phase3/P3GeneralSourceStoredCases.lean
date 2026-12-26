import P3GeneralSourceCallbackCases
import P3GeneralSourceExitCases

namespace Production.Standard.General.Source.Raw.Tests.StoredCases
open PartC RequestTests Request ProbeRunCases
open GroupCases (groupHead)
open InstanceCases (tally zero)
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 36000

def inc := "inc::proc(x:int)->int{return x+1}\n"
def both := inc ++ "dec::proc(y:int)->int{return y-1}\n"
def ok (code : String) (src := both) (action := "build") :=
  InstanceCases.run src code action == zero

#guard ok "f:=inc;if f(41)!=42{spin()}"
#guard ok "f:proc(z:int)->int=inc;if f(z=41)!=42{spin()}"
#guard ok "f:=inc;f=dec;if f(43)!=42{spin()}"
#guard ok "f:proc(z:int)->int=pick;if f(z=41)!=42{spin()}" groupHead
#guard tally both "f:=inc;v:=f(y=41)" == none
#guard tally both "f:fn(int)->int=inc" == none

-- Copy a value rather than a cell. Parallel writes sample both old
-- values. Labels belong to the receiving type through every write.
def copy := "f:=inc;old:=f;f=dec;if f(43)!=42 || old(41)!=42{spin()}"
def swap := "f,g:=inc,dec;f,g=g,f;if f(43)!=42 || g(41)!=42{spin()}"
def named := "f:proc(z:int)->int=inc;f=dec;if f(z=43)!=42{spin()}"
#guard ok copy
#guard ok copy both "run"
#guard ok swap both "vet"
#guard ok named
#guard ok "f:=inc;f=dec;if f(x=43)!=42{spin()}"
#guard ok "f:=inc;{f:=dec;if f(43)!=42{spin()}};if f(41)!=42{spin()}"
#guard ok "f:=inc;if false {f=dec};if f(41)!=42{spin()}"
#guard ok "f:=inc;if true {f=dec};if f(43)!=42{spin()}"
#guard tally both "f:=inc;f=dec;x:=f(y=43)" == none
#guard tally both "f:=inc;x:=f(false)" == none
#guard tally both "f:=inc;x:=f()" == none
#guard tally both "f:=inc;x:bool=f(2)" == none
#guard tally both "f:=inc;f=plus" == none
#guard tally groupHead "f:=pick" == none
#guard tally groupHead "f:proc(int)->bool=pick" == none

-- Storing nil is distinct from executing it. Queries read only the
-- interface. A zero-initialized cell may be filled on a runtime arm.
def sig := "f:proc(z:int)->int"
def probe := ";x:ti.result_type_of(f(z=41))=42;if x!=42{spin()}"
#guard ok (sig ++ ";f=inc;if f(z=41)!=42{spin()}")
#guard ok (sig ++ "=nil;f=inc;if f(41)!=42{spin()}")
#guard ok (sig ++ probe)
#guard ok (sig ++ "=nil" ++ probe)
#guard ok ("f:=inc;f=nil;f=dec;if f(43)!=42{spin()}")
#guard tally both "f:=nil" == none
#guard tally both "f:int=nil" == none
#guard tally both (sig ++ ";x:ti.result_type_of(f(x=41))=42") == none
#guard tally both (sig ++ ";x:ti.result_type_of(f(false))=42") == none

-- Neither a known initializer nor a single remaining candidate
-- turns a runtime read into explicit compile-time execution.
#guard ok "f:=twice;if f(21)!=42{spin()}"
#guard ok "f:proc(z:int)->int=twice;if f(z=21)!=42{spin()}"
#guard ok "f:proc(z:int)->int=twice;f=inc;if f(z=41)!=42{spin()}"
#guard tally both "f:proc(int)->int=twice;g:fn(int)->int=f" == none
#guard tally both "f:=twice;f=inc" == none
#guard openCase both "f:=twice;x:=#run f(21)"
#guard openCase both "f:=inc;x:=#run f(41)"
#guard ok "f:=inc;if (#runtime f(41))!=42{spin()}"
def apply := both ++ "apply::proc(cb:proc(z:int)->int)->int{return cb(z=41)}\n"
#guard ok "f:=dec;f=inc;if apply(f)!=42{spin()}" apply
#guard ok "f:=dec;if apply(f)!=40{spin()}" apply "run"
#guard tally apply "f:=inc;v:=apply(f)" == some 0
#guard tally apply "v:=apply(inc)" == some 1

-- Nil is a value. A guard reads the current cell and short circuits
-- the call. The pure caller enforces the nil trap at the call site.
def safe := "use::fn(cb:fn(x:int)->int)->int{if cb==nil{return 42};cb(21)}\n"
def unchecked := "use::proc(cb:fn(x:int)->int)->int{return cb(21)}\n"
def checked := "use::fn(cb:fn(x:int)->int)->int{cb(21)}\n"
def nilCall := "f:fn(int)->int=nil;v:=use(f)"
def fault (src code : String) := (Optionals.crashed (input src code)).map Prod.snd
#guard ok "f:=inc;g:=f;if f!=g || f==nil{spin()};g=dec;if g==f{spin()}"
#guard ok "f:=inc;g:=f;f=nil;if f!=nil || nil==g || f==g {spin()}"
#guard ok "f:fn(int)->int=nil;if f!=nil && f(21)!=42 {spin()}"
#guard ok "f:fn(int)->int=nil;if use(f)!=42{spin()}" safe
#guard InstanceCases.evaluate safe "use(nil)" == Jobs.expected [42]
#guard InstanceCases.evaluate safe "use(cb=nil)" == Jobs.expected [42]
#guard ok "f:=twice;if use(f)!=42{spin()}" safe
#guard fault checked nilCall == some "Cannot call a nil fn callback"
#guard fault unchecked nilCall == none
#guard tally both "f:=inc;if f<nil {spin()}" == none
#guard tally both "f:=inc;if f==1 {spin()}" == none
#guard tally both "f:=inc;if f==plus {spin()}" == none
#guard tally apply "v:=apply(nil)" == some 0

-- Selection chooses only one value. Later assignment of the source
-- variable cannot retarget that value, even through a helper.
def pick := "choose::proc(b:bool)->proc(z:int)->int{if b{return inc};return dec}\n"
#guard ok "f:=inc;g:=dec;h:=false?f:g;g=inc;if h(x=43)!=42{spin()}"
#guard ok "h:=true?inc:dec;if h(41)!=42{spin()}"
#guard ok "f:=inc;g:=dec;if (false?f:g)(43)!=42{spin()}"
#guard ok "f:=inc;g:=dec;if apply(true?f:g)!=42{spin()}" apply
#guard ok "f:=choose(false);if f(z=43)!=42{spin()}" (both ++ pick)
#guard ok "if choose(true)(z=41)!=42{spin()}" (both ++ pick)
#guard tally (both ++ pick) "v:=choose(true)(x=41)" == none
#guard tally both "f:=inc;h:=false?f:plus" == none

-- Type aliases keep the call labels, grouped declarations keep the
-- pairing of the retained slots, and a parameter default is taken from
-- the static interface instead of a later provider.
def alias := both ++ "CB::proc(z:int)->int\nOther::CB\n"
def pureAlias := "CB::fn(z:int)->int\n"
def minus := "minus::proc(x:int,y:int=2)->int{return x-y}\n"
#guard ok "f:CB=inc;f=dec;if f(z=43)!=42{spin()}" alias
#guard ok "f:Other=inc;if f(z=41)!=42{spin()}" alias "vet"
#guard ok "f:CB=twice;if f(z=21)!=42{spin()}" pureAlias
#guard ok "CB::proc(z:int)->int;f:CB=inc;if f(z=41)!=42{spin()}"
#guard tally alias "f:CB=inc;v:=f(x=41)" == none
#guard tally (pureAlias ++ both) "f:CB=inc" == none
#guard ok "_,f:=inc,dec;if f(y=43)!=42{spin()}"
#guard ok "if f:=inc;f(x=41)!=42{spin()}"
#guard ok "f:=plus;f=minus;if f(43)!=42{spin()}" minus
#guard ok "f:=plus;f=minus;if f(y=2,x=44)!=42{spin()}" minus
#guard ok "f:=inc;g:proc(w:int)->int=f;if g(w=41)!=42{spin()}"
#guard ok "h:proc(bool)->bool=pick;if !h(false){spin()}" groupHead
#guard ok "if (true?inc:nil)(41)!=42{spin()}"
#guard ok "f:=inc;g:=dec;x:ti.result_type_of((true?f:g)(41))=42;if x!=42{spin()}"
#guard ok "f:=inc;g:=dec;if (true?f:g)(x=41)!=42{spin()}"
#guard openCase both "f:=inc;g:=dec;x:=#run (true?f:g)(41)"
#guard ok "a:=inc;b:=dec;f:=a;defer {if f(43)!=42{spin()}};f=b"
#guard ok "f:=inc;if f(41)!=42{spin()}" (inc ++ "@(unused) dec::proc(x:int)->int{return x-1}\n")
#guard (Jobs.error (input ("@(unused) " ++ both) "f:=inc;v:=f(41)")).any (·.rule == "attr-unused")

-- Inspect the dispatch event. An ordinary procedure has a caller
-- obligation at nil, rather than a checked trap or missing translation.
def events {m : Flow.Machine} : Nat → Flow.Config m → Option (List Bool)
  | 0,_ => none
  | n+1,q => match Flow.first q with
    | .inl (.returned []) => some []
    | .inl _ => none
    | .inr e => do
      if let some (.indirect k) := e.access then
        if k.isNone then return [false]
        return true :: (← events n e.after)
      guard (Flow.passes q.1 e.access)
      events n e.after

def calls (src code : String) := do
  let .executable r := (← Jobs.sample (input src code)).leaf | none
  let q ← Flow.enter r.project.machine (Flow.initial [] [])
  events 700 q

#guard calls unchecked nilCall == some [false]
#guard calls safe nilCall == some []
#guard calls both (sig ++ "=nil" ++ probe) == some []
#guard calls both copy == some [true,true]
#guard calls both "f:=inc;if false {f(0)};v:=f(41)" == some [true]

-- Use an actual side effect in the target expression and arguments.
-- Detect reversal, duplicating a child, or skipping the named routing.
def order := "digits::proc(x,y:int)->int{return x*10+y}
before::proc(a:[]int)->proc(l,r:int)->int{a[0]=a[0]*10+1;return digits}
mark::proc(a:[]int,v:int)->int{a[0]=a[0]*10+v;return v}
"
def ordered := "a:=[0];n:=before(a[:])(r=mark(a[:],2),l=mark(a[:],4));if n!=42 || a[0]!=124{spin()}"
#guard ok ordered order
#guard calls order ordered == some [true]

def unused := "@(unused) " ++ both
#guard (Jobs.error (input unused "f:=false?inc:dec;v:=f(43)")).any (·.rule == "attr-unused")
#guard (Jobs.error (input unused "f:=dec;if f==inc{spin()}")).any (·.rule == "attr-unused")
#guard ok "f:=dec;if f(43)!=42{spin()}" unused

-- A signature-compatible but unselected procedure never supplies
-- a witness. Follow an actual provider even after a slot read.
def alloc := "other::proc(x:int)->int{a~:=make([]int,2);return x}\n"
def promised := inc ++ alloc ++ "@(no_alloc) use::proc()->int{f:=inc;return f(41)}\n"
#guard ok "if use()!=42{spin()}" (promised.replace alloc "")
#guard ok "if use()!=42{spin()}" promised
#guard (Jobs.error (input (promised.replace "f:=inc" "f:=other") "n:=use()")).any
  (·.rule == "attr-no-alloc")
#guard (Jobs.error (input (promised.replace "f:=inc;return f" "return other") "n:=use()")).any
  (·.rule == "attr-no-alloc")

def reader := "peek::proc(a:[]int)->int{return a[0]}\n"
def writer := "put::proc(a:[]int)->int{a[0]=1;return a[0]}\n"
def loan := "a:=[42];v:>a[:];f:=peek;if f(v)!=42 {spin()}"
-- Mutable slots do not acquire the initializer's read-only guarantee.
#guard (Jobs.error (input reader loan)).any (·.rule == "binding-slice")
#guard (Jobs.error (input (reader ++ writer) loan)).any (·.rule == "binding-slice")
#guard (Jobs.error (input (reader ++ writer) (loan.replace "f:=peek" "f:=put"))).any
  (·.rule == "binding-slice")
#guard ok (loan.replace "f:=peek" "f:>peek") (reader ++ writer)
#guard ok (loan.replace "f(v)" "f(a[:])") (reader ++ writer)
#guard (Jobs.error (input (reader ++ writer) (loan ++ ";put(v)"))).any (·.rule == "binding-slice")
#guard (Jobs.error (input (reader ++ writer) (loan ++ ";v[0]=2"))).any (·.rule == "binding-immutable")

end Production.Standard.General.Source.Raw.Tests.StoredCases
