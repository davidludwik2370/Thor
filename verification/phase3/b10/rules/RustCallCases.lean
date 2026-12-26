import RustCalls

namespace Independent.RustCalls.Tests
open Cargo (Files ascii)
open RustStatic (Origin Catalog)
set_option autoImplicit false

private def flags := ["--crate-name","app","--edition=2021","--crate-type=bin"]
private def read (source : String) (depth := 8) (opts : List String := [])
    (files : Files := []) (libs : Catalog := []) : Option Nat := do
  let .ok p ← RustStatic.linked libs (("app.rs",ascii source)::files) "app.rs" (flags ++ opts) [] | none
  status (← replay p depth main)

private def dispatch := "fn main(){std::process::exit(entry());}"
private def chain := dispatch ++ "fn entry()->i32{next()}fn next()->i32{return 11i32;}"
private def choose := dispatch ++ " #[cfg(feature=\"fast\")]fn entry()->i32{3i32} " ++
  "#[cfg(not(feature=\"fast\"))]fn entry()->i32{9i32}"
private def caller := "fn main(){std::process::exit(support::entry());}"
private def dep : Origin := ⟨"support","libsupport.rlib","lib.rs",[]⟩
private def opts := ["--extern","support=libsupport.rlib"]
private def lib (value : String) := ascii ("pub fn entry()->i32{" ++ value ++ "}")

#guard RustStatic.atom ["0i32"] == some (.number 0)
#guard RustStatic.atom ["2147483647i32"] == some (.number 2147483647)
#guard (RustStatic.atom ["2147483648i32"]).isNone
#guard (RustStatic.atom ["01i32"]).isNone
#guard (RustStatic.atom ["i32"]).isNone
#guard (RustStatic.atom ["3x32"]).isNone
#guard (RustStatic.atom ["a3i32"]).isNone
#guard read "fn main(){}" == some 0
#guard read "fn main(){return;}" == some 0
#guard read "fn main(){entry();}fn entry()->i32{4i32}" == some 0
#guard read "fn main(){entry();}fn entry()->i32{std::process::exit(4i32);}" == some 4
#guard read "fn main(){return entry();}fn entry(){std::process::exit(5i32);}" == some 5
#guard read "fn main(){std::process::exit(3i32);}" == some 3
#guard read "fn main(){std::process::exit(255i32);}" == some 255
#guard read "fn main(){std::process::exit(256i32);}" == none
#guard read "fn main(){std::process::exit(2147483648i32);}" == none
#guard read chain 2 == none
#guard read chain 3 == some 11
#guard read chain 100 == some 11
#guard read (dispatch ++ "fn entry()->i32{next()}fn next()->i32{std::process::exit(12i32)}") == some 12
#guard read "fn main(){}fn next(){std::process::exit(12i32);}" == some 0
#guard read (dispatch ++ "fn entry()->bool{false}") == none
#guard read "fn main(){std::process::exit(());}" == none
#guard read dispatch == none
#guard read (dispatch ++ "fn entry()->i32{4i32;}") == none
#guard read (dispatch ++ "fn entry()->i32{entry()}") 100 == none
#guard read "fn main(){a()}fn a(){b()}fn b(){a()}" 100 == none
#guard read choose == some 9
#guard read choose 2 ["--cfg","feature=\"fast\""] == some 3
#guard read caller 2 opts [("lib.rs",lib "3i32")] [dep] == some 3
#guard read caller 2 opts [("lib.rs",lib "4i32")] [dep] == some 4
#guard read caller 2 opts [("lib.rs",lib "13i32")] [dep] == some 13
#guard read caller 2 opts [("lib.rs",lib "13i32")] [] == none
#guard read caller 2 opts [("lib.rs",lib "13i32")] [dep,dep] == none
#guard read ("mod support;" ++ caller) 2 [] [("support.rs",lib "3i32")] == some 3
#guard read ("mod support;" ++ caller) 2 [] [("support.rs",lib "4i32")] == some 4
#guard read ("mod support;" ++ caller) 2 [] [("support.rs",lib "13i32")] == some 13

-- Domain checks for the relation itself, independent of the replay depth.
theorem cycle : ¬ ∃ code, Exits [⟨main,.unit,.call main,.value⟩] code := by
  rintro ⟨n,x,run,_⟩
  obtain ⟨d,h⟩ := complete run
  have miss (i : Nat) : replay [⟨main,.unit,.call main,.value⟩] i main = none := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [replay]
      exact (show (replay [⟨main,.unit,.call main,.value⟩] i main).bind
        (finish .unit .value) = none by rw [ih]; rfl)
  have ok := h 0
  rw [miss] at ok
  cases ok

end Independent.RustCalls.Tests
