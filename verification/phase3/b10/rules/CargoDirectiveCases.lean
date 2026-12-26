import CargoDirectives

namespace Independent.Cargo.Inputs.DirectiveTests
open Independent.Cargo
set_option autoImplicit false

def output (s : String) := directives "app" (ascii s)
def observed (s : String) :=
  (output s).bind fun d => (compileEnv d ⟨[],id,[("K","prior")]⟩).lookup "K"

#guard observed "cargo:rustc-env=K=one\n" == some "one"
#guard observed "cargo:rustc-env=K=two\n" == some "two"
#guard observed "cargo:rustc-env=K=a=b #test\n" == some "a=b #test"
#guard observed "cargo:rustc-env=K=\n" == some ""
#guard observed "cargo:rustc-env=K=one\ncargo:rustc-env=K=two\n" == none
#guard (output "cargo:rerun-if-changed=../file\ncargo:rustc-env=K=1\n").map (·.watch) ==
  some ["../file"]
#guard (output "cargo:rustc-link-arg-bin=app=-Wl,--option=a\n").map (·.link) ==
  some ["-C","link-arg=-Wl,--option=a"]
#guard (output "cargo:rustc-link-arg-bin=second=bogus\n").isNone
#guard (output "cargo:rustc-env=broken\n").isNone
#guard (output "cargo:other=ignored\n").isNone
#guard (directives "app" [240,255]).isNone

end Independent.Cargo.Inputs.DirectiveTests
