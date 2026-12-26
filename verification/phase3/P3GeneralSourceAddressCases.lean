import P3GeneralSourceMemberCases

namespace Production.Standard.General.Source.Raw.Tests.AddressCases
open PartC RequestTests Request MemberCases
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 13000000

def linked := "R::struct{using q:^Q}\n"
def byRef := "write::proc(using p:^P){x=42}
alias::proc(using p:^P)->^int{return &x}
read::proc(using p:^P)->int{return x+41}
"

-- A write through any spelling of a field must be observable through
-- its original path. The address of a field aliases that same slot.
#guard returning "p:=P{};r:=&p; r.x=n+1;return p.x" == words [42]
#guard returning "p:=P{};r:=&p;using r;x=n+1;return p.x" == words [42]
#guard returning "p:=P{};r:>&p;using r;x=n+1;return p.x" == words [42]
#guard returning "p:=P{};r:=&p;r^.x=n+1;return p.x" == words [42]
#guard returning "p:=P{};r:=&p;r^=P{x=n+1};return p.x" == words [42]
#guard returning "p:=P{};r:=&p.x;r^=n+1;return p.x" == words [42]
#guard returning "p:=P{}; a:=&p.x; b:=&p.q.x; a^=n;return b^+1" == words [42]
#guard returning "p:=P{};r:=&p; using r; other:=P{};r=&other; x=n+1;return other.x-p.x" == words [42]
#guard returning "p:=P{};r:=&p; using r; {defer x=n};return p.x+1" == words [42]
#guard returning "p:=P{};r:=&p;t:=&r;t^^.x=n+1;return p.x" == words [42]
#guard returning "a:=0;r:=&a;r^=n+1;return a" == words [42]

-- Copying the header preserves the target. Rebinding the header must
-- change subsequent selections, including ones opened before the write.
#guard returning "base:=Q{};r:=R{&base};r.x=n+1;return base.x" linked == words [42]
#guard returning "base:=Q{};r:=R{&base};using r;x=n+1;return base.x" linked == words [42]
#guard returning "a:=Q{};r:=R{&a};s:=r;s.x=n+1;return r.x" linked == words [42]
#guard returning "a:=Q{};b:=Q{};r:=R{&a};using r;r.q=&b;x=n+1;return b.x-a.x" linked == words [42]
#guard returning "a:=Q{};b:=Q{};r:=R{&a};using r;{defer x=n+1;r.q=&b};return b.x-a.x" linked == words [42]

-- Ordinary field paths still compose through returned records, fixed
-- array elements and self-referential pointer layouts.
def helpers := "Link::struct{x:int,next:^Link}
getQ::proc(p:^P)->Q{return p.q}
keep::proc(p:^P)->^P{return p}
"
#guard returning "p:=P{};p.q.x=n;ptr:=&p.q;ptr.x+=1;return p.x" == words [42]
#guard returning "a:=[n,0];r:=&a[0];r^+=1;return a[0]" == words [42]
#guard returning "p:=P{x=n};v:=&p;using v.q; x+=1;return p.x" == words [42]
#guard returning "a:=Q{};b:=Q{};r:=R{&a};using r;r=R{&b};x=n+1;return b.x-a.x" linked == words [42]
#guard returning "p:=P{};p.q.x=n;return getQ(&p).x+1" helpers == words [42]
#guard returning "p:=P{x=n};return keep(&p).x+1" helpers == words [42]
#guard returning "p:=P{x=n};ptr:=&p;ptr^.y=1;return ptr.x+ptr.y" == words [42]
#guard returning "p:=P{};r:=&p;using (r.q);x=n+1;return p.x" == words [42]
#guard returning "node:=Link{x=n};p:=&node;node.next=p;return p.next.x+1" helpers == words [42]
#guard returning "node:=Link{x=n};node.next=&node;return node.next.next.x+1" helpers == words [42]
#guard returning "node:=Link{x=n};b:=Link{next=&node};return b.next.x+1" helpers == words [42]

-- Parameter openings can expose a writable target even though the
-- parameter slot itself is read-only. Return the borrow to its caller.
#guard returning "p:=P{};write(&p);return p.x" byRef == words [42]
#guard returning "p:=P{};a:=alias(&p);a^=n+1;return p.x" byRef == words [42]
#guard returning "p:=P{};r:=&p;return read(r)+1" byRef == words [42]
#guard works "p:=P{};write(&p);if p.x!=42{spin()}" byRef "run"
#guard works "p:=P{};ptr:=alias(&p);ptr^=1;if read(&p)!=42{spin()}" byRef "vet"
#guard works "p:=P{};put(&p);if p.x!=42{spin()}" "@private put::proc(using p:^$T){x=42}\n"
#guard (api (program "" (linked ++ byRef))).any fun a =>
  a.types.contains ⟨"R",8,8,[("q",0,"^Q")]⟩ &&
  a.signatures.contains ("alias","proc",["^P"],["^int"])

-- Reaching a type via a pointer cannot justify an initializer, invent
-- a pointer target, grant mutation on the header or extend a lifetime.
#guard MemberCases.unresolved "r:=R{x=42}" linked
#guard MemberCases.immutable "p:>P{};a:=&p.x"
#guard MemberCases.immutable "p:=P{};r:>&p;r=&p"
#guard MemberCases.rejected "p:=P{};r:=&p;using r;x:=42"
#guard MemberCases.unresolved "p:=P{};r:=&p;using r;flag=42"
#guard MemberCases.rejected "p:=P{};r:=&p;using r;using p"
#guard MemberCases.unresolved "p:=P{};r:=&p;r^=Q{}"
#guard MemberCases.unresolved "p:=P{};a:=&p.x;a^=true"
#guard MemberCases.unresolved "" "bad::proc()->^int{p:=P{};return &p.x}\n"
#guard MemberCases.unresolved "" (byRef ++ "bad::proc()->^int{p:=P{};return alias(&p)}\n")
#guard MemberCases.unresolved "" (linked ++ "bad::proc()->R{a:=Q{};return R{&a}}\n")
#guard MemberCases.unresolved "" "bad::proc()->(int,^int){z:=0;return 1,&z}\n"
#guard MemberCases.unresolved "" "bad::proc()->(addr:^int){z:=0;addr=&z;return}\n"
#guard MemberCases.unresolved "" "bad::proc(p:P)->^int{return &p.x}\n"
#guard MemberCases.unresolved "" "bad::fn(p:^P)->int{return p.x}\n"

#guard MemberCases.unresolved "" "bad::proc()->^int{a:=[1,2];return &a[1]}\n"
#guard (Jobs.error (program "" "bad::proc(#ro a:[]int)->^int{return &a[0]}\n")).any
    (·.rule == "binding-slice")
#guard MemberCases.unresolved "outer:=P{};ptr:=&outer.x;{inner:=P{};ptr=&inner.x};_=ptr^"
#guard MemberCases.unresolved "a:=Q{};r:=R{&a};{b:=Q{};r.q=&b};_=r.x" linked
#guard MemberCases.unresolved "" (linked ++ "bad::fn(r:R)->int{return r.x}\n")

end Production.Standard.General.Source.Raw.Tests.AddressCases
