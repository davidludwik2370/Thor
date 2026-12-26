import RustPrefix

namespace Independent.RustSegment.Tests
open Independent.Cargo (ascii)
open Independent.Cargo.Inputs (Env)
set_option autoImplicit false

private def line : Code := .line [.raw "result=", .capture "x"]
private def localX (s : String) : Code := .bind "x" (.lit s)
private def test : Test := ⟨"K","yes"⟩
private def flag := Code.branch test (.seq (localX "changed") line)
private def input := "if env::var(\"K\").as_deref()==Ok(\"yes\"){let x=\"changed\";println!(\"result={x}\");}"
private def init : State := ⟨[("x","old")],ascii "first\n"⟩
private def enabled : Env := [("K","yes")]
private def execute (s : String) := run flag enabled init (ascii s)

#guard execute input == some ⟨⟨init.locals,ascii "first\nresult=changed\n"⟩,[]⟩
#guard run flag [] init (ascii input) == some ⟨init,[]⟩
#guard run flag [("K","YES")] init (ascii input) == some ⟨init,[]⟩
#guard run (.seq flag line) enabled init (ascii (input ++ "println!(\"result={x}\");\n// end\n}")) ==
  some ⟨⟨init.locals,ascii "first\nresult=changed\nresult=old\n"⟩,ascii "\n// end\n}"⟩
#guard (execute (" // skip this\n" ++ input ++ "  let more = 0;")).map (·.rest) ==
  some (ascii "  let more = 0;")
#guard (execute ("//" ++ input)).isNone
#guard (execute ("/// doc\n" ++ input)).isNone
#guard (execute ("//! doc\n" ++ input)).isNone
#guard (execute (input ++ " // next\n else {}")).isNone
#guard (execute (input ++ ".method();")).isNone
#guard (execute (input.replace "if env" "ifenv")).isNone
#guard (execute (input.replace "let x" "letx")).isNone
#guard (execute (input.replace "changed" "different")).isNone
#guard (execute (input.replace ";}" "}")).isNone
#guard (execute (input.replace ";}" ";")).isNone
#guard (run (.seq flag line) [] {} (ascii (input ++ "println!(\"result={x}\");"))).isNone
#guard (run (.branch test line) [] {} (ascii (input.replace "let x=\"changed\";" ""))).isNone
#guard ((Code.bind "value" (.choose test (.lit "yes") (.name "missing"))).scope []).isNone
#guard ((Code.bind "x" (.name "x")).scope []).isNone
#guard (run (.bind "x" (.name "x")) [] init (ascii "let x=x;")).map (·.state.locals) ==
  some [("x","old"),("x","old")]
#guard (run (.line [.raw "// abc"]) [] {} (ascii "println!(\"// abc\");")).map
  (·.state.output) == some (ascii "// abc\n")
#guard (run line [] ⟨[("x","é")],[]⟩ (ascii "println!(\"result={x}\");")).isNone
#guard ((Code.line [.raw "{x}"]).scope ["x"]).isNone
#guard ((Code.line [.raw "\\n"]).scope []).isNone
#guard ["_", "1foo", "Ok", "fn", "yield", "x-y", ""].all (fun n => !localName n)

end Independent.RustSegment.Tests
