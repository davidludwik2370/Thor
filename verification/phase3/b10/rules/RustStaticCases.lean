import RustStaticLink

namespace Independent.RustStatic.Tests
open Cargo (Files ascii)
set_option autoImplicit false

private def mainFile := "pkg/src/start.rs"
private def args := ["--crate-name","app","--edition=2021","--crate-type=bin"]
private def fast := ["--cfg","feature=\"fast\""]
private def tool : Origin := ⟨"tools","lib.x","more/lib.rs",[]⟩
private def depFlags := ["--extern","tools=lib.x"]
private def read (main : String) (flags : Words := []) (rest : Files := [])
    (db : Catalog := []) :=
  linked db ((mainFile,ascii main) :: rest) mainFile (args ++ flags) []
private def accepts (r : Option Result) := match r with
  | some (.ok _) => true
  | _ => false
private def error (r : Option Result) := match r with
  | some (.error e) => some e
  | _ => none
private def code (r : Option Result) := r.bind Except.toOption
private def start : Binding := ⟨[],"main"⟩
private def named (s : String) : Binding := ⟨[],s⟩
private def empty : Program := [⟨start,.unit,.unit,.value⟩]
private def small := "fn main() {}"
private def caller := "fn main(){std::process::exit(entry());}"
private def alternate := "#[cfg(feature=\"fast\")] fn entry()->i32 { 4i32 } " ++
  "#[cfg(not(feature=\"fast\"))] fn entry()->bool { true }"

#guard code (read small) == some empty
#guard code (read "fn main() {return;}" (fast ++ ["-C","opt-level=3"])) == some empty
#guard code (derive [("x.rs",ascii small)] "x.rs" ["--edition=2021"] []) == some empty
#guard code (read (caller ++ alternate) fast) == some
  [⟨start,.unit,.call (named "entry"),.exit⟩,⟨named "entry",.int32,.number 4,.value⟩]
#guard error (read (caller ++ alternate)) == some (.mismatch start .int32 .boolean)
#guard error (read "fn main(){true}") == some (.mismatch start .unit .boolean)
#guard accepts (read "fn main(){true;}")
#guard error (read "fn main()->i32{1i32}") == some .entry
#guard error (read "fn other(){}") == some .entry
#guard error (read (small ++ small)) == some (.duplicate start)
#guard error (read (small ++ " fn unused()->bool { () }")) ==
  some (.mismatch (named "unused") .boolean .unit)
#guard accepts (read (small ++ " #[cfg(feature=\"fast\")] fn unused()->bool { () }"))
#guard error (read (small ++ " #[cfg(feature=\"fast\")] fn unused()->bool { () }") fast) ==
  some (.mismatch (named "unused") .boolean .unit)
#guard accepts (read "fn main(){a();}fn a()->bool{b()} fn b()->bool{a()}")
#guard error (read "fn main(){missing();}") == some (.missing start (named "missing"))
#guard accepts (read "fn main() { // leading newline\n return (); }")
#guard (read (small ++ " unexpected")).isNone
#guard (read "fn main() { let x = 1; }").isNone
#guard (read "fn main() { std: :process::exit(1i32) }").isNone
#guard (read "fn main() - > () { () }").isNone
#guard (read "fn main(){2147483648i32;}").isNone
#guard (read "fn main(){0;}").isNone
#guard (read "fn main(){#[cfg(test)] let x = 1;}").isNone
#guard (read "fn main(){} #[cfg(test)] fn main(){}").isNone
#guard (read small ["--cfg","unix"]).isNone
#guard (read small ["-C","unknown=1"]).isNone
#guard (read small ["--extern","lost=none"]).isNone

private def entry := "mod layer;fn main(){std::process::exit(layer::sub::run())}"
private def nested (sub run : String) : Files :=
  [("pkg/src/layer.rs",ascii (sub ++ "mod sub;")),("pkg/src/layer/sub.rs",ascii run)]
private def answer := "pub fn run()->i32{21i32}"
#guard accepts (read entry [] (nested "pub " answer))
#guard error (read entry [] (nested "" answer)) == some (.invisible start ⟨["layer"],"sub"⟩)
#guard error (read entry [] (nested "pub " "fn run()->i32{0i32}")) ==
  some (.invisible start ⟨["layer","sub"],"run"⟩)
#guard error (read entry [] (nested "pub " "pub fn run()->bool{false}")) ==
  some (.mismatch start .int32 .boolean)
#guard (read entry).isNone

private def invoke := "fn main(){std::process::exit(tools::run())}"
private def files (src : String) : Files := [(tool.root,ascii src)]
#guard code (read invoke depFlags (files answer) [tool]) == some
  [⟨start,.unit,.call ⟨["tools"],"run"⟩,.exit⟩,⟨⟨["tools"],"run"⟩,.int32,.number 21,.value⟩]
#guard error (read invoke depFlags (files "pub fn run()->bool{false}") [tool]) ==
  some (.mismatch start .int32 .boolean)
#guard error (read invoke depFlags (files "pub fn run()->i32{false}") [tool]) ==
  some (.mismatch ⟨["tools"],"run"⟩ .int32 .boolean)
#guard error (read invoke depFlags (files "fn run()->i32{1i32}") [tool]) ==
  some (.invisible start ⟨["tools"],"run"⟩)
#guard (read invoke depFlags (files answer) []).isNone
#guard (read invoke depFlags (files answer) [tool,tool]).isNone
#guard (read invoke depFlags (files answer) [{tool with artifact := "wrong"}]).isNone
#guard (read invoke depFlags (files answer) [{tool with name := "wrong"}]).isNone
#guard (read invoke depFlags [] [tool]).isNone
#guard (read ("mod tools;" ++ invoke) depFlags (("pkg/src/tools.rs",[]) :: files answer) [tool]).isNone
#guard accepts (read "mod m;fn main(){m::go()}" depFlags
  (("pkg/src/m.rs",ascii "pub fn go(){tools::run();}") :: files answer) [tool])
#guard accepts (read "mod m;fn main(){m::go()}" depFlags
  (("pkg/src/m.rs",ascii "mod tools;pub fn go(){tools::run()}") ::
   ("pkg/src/m/tools.rs",ascii "pub fn run(){}") :: files answer) [tool])
#guard (read invoke depFlags (files ("pub " ++ answer)) [tool]).isNone

end Independent.RustStatic.Tests
