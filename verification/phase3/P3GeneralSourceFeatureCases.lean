import P3GeneralSourceMemberCases

namespace Production.Standard.General.Source.Raw.Tests.FeatureCases
open RequestTests MemberCases
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 13000000

def viaStmt := "p:=P{};using p;x=42"
def disabled := "#+feature !using-stmt\n"
def file (before body : String) := before ++ "package main\n" ++ records ++ "main::proc(){" ++ body ++ "}\n"

#guard Jobs.out (tagged "dynamic-literals using-stmt" viaStmt) == Jobs.expected []
#guard Jobs.out (tagged "using-stmt\tglobal-context" viaStmt) == Jobs.expected []
#guard Jobs.out (tagged "!global-context" viaStmt) == Jobs.expected []
#guard Jobs.out (tagged "dynamic-literals // !using-stmt" viaStmt) == Jobs.expected []
#guard Jobs.out (tagged "!using-stmt\n#+feature using-stmt" viaStmt) == Jobs.expected []
#guard Jobs.out (tagged "using-stmt\n#+feature !using-stmt" viaStmt) == Jobs.expected []
#guard (Jobs.error (tagged "using-stmt !using-stmt" viaStmt)).isSome
#guard (Jobs.error (tagged "!using-stmt using-stmt" viaStmt)).isSome
#guard (Jobs.error (tagged "global-context !using-stmt" viaStmt)).isSome
#guard (Jobs.sample (tagged "using-stmt,global-context" viaStmt)).isNone
#guard (Jobs.sample (tagged "unknown" "p:=P{};p.x=1")).isNone

-- Same source, distinct native and Thor defaults. Check the location of
-- the syntactic use and keep the policy of another file out of it.
def reason (app : Option Universe) :=
  match inspect app with
  | .issue c => some (c.rule,c.location)
  | _ => none
def mainFile := ("m.thor",file "#+feature using-stmt\n" viaStmt)
def helper := "package main\nread::proc(using p:P)->int{return x}\n"
def other (name before : String) := variants [mainFile,(name,before ++ helper)]

#guard inspect (variants [("m.thor",file "" viaStmt)]) == .next
#guard reason (variants [("m.odin",file "" viaStmt)]) ==
  some ("program-odin",("/p/m.odin",93,100))
#guard inspect (variants [("m.odin",file "#+feature using-stmt\n" viaStmt)]) == .next
#guard inspect (variants [("m.odin",file "" "p:=P{};p.x=1")]) == .next
#guard inspect (other "a.thor" "") == .next
#guard inspect (other "a.odin" "#+feature using-stmt\n") == .next
#guard reason (other "a.odin" "") == some ("program-odin",("/p/a.odin",30,33))
#guard reason (other "a.thor" disabled) == some ("program-odin",("/p/a.thor",52,55))
#guard inspect (variants [mainFile,("a.thor",disabled ++ "package main\nwhen false {read::proc(using p:P)->int{return x}}\n")]) == .next
#guard (reason (variants [mainFile,("a.thor",disabled ++ "package main\nCallback::proc(using p:P)\n")])).isSome
#guard (reason (variants [mainFile,("a.thor",disabled ++ "package main\ninvoke::proc(cb:proc(using p:P)){}\n")])).isSome

-- A file enabling statements cannot grant a hook a global context.
def hookWith (tag : String) := variants [("m.thor",file ("#+feature " ++ tag ++ "\n") viaStmt ++
    "@(init) start::proc(){}\n")]
#guard inspect (hookWith "using-stmt global-context") == .next
#guard (reason (hookWith "using-stmt")).isSome
#guard (reason (hookWith "using-stmt global-context !global-context")).isSome
#guard inspect (exampleOf "main::proc(){}") .build ["-feature:using-stmt"] == .missing

end Production.Standard.General.Source.Raw.Tests.FeatureCases
