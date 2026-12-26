import CargoFragment
namespace Independent.Cargo.Cases
set_option autoImplicit false

private def exampleFiles (dir : List String) (path : String) (ed := "2021") : Files :=
  [(join dir "Cargo.toml",manifest "example" ed path),(join dir path,ascii "fn main() {}")]

#guard check (exampleFiles [] "main.rs") [] "example" == some .returnsUnit
#guard check (exampleFiles ["pkg"] "src/main.rs" "2018") ["pkg"] "example" == some .returnsUnit
#guard check (exampleFiles [] "another/directory/here/main.rs" "2024") [] "example" == some .returnsUnit
#guard select (exampleFiles ["pkg"] "src/main.rs") ["pkg"] "example" ==
  some ⟨"pkg/src/main.rs","2021"⟩
#guard check (exampleFiles [] "src/main.rs") [] "other" == none
#guard check (exampleFiles [] "src/main.rs" "1999") [] "example" == none
#guard check (exampleFiles ["pkg"] "main.rs") [] "example" == none
#guard check (exampleFiles [".."] "main.rs") [".."] "example" == none
#guard ["", "/main.rs","./main.rs","a/../main.rs","a//main.rs","a/","a\\main.rs","a\"b"].all
  fun path => (select (exampleFiles [] path) [] "example").isNone

#guard ["","1bad","-not","bad.name","build","deps","examples","incremental"].all
  fun bin => (decode bin (manifest bin "2021" "main.rs")).isNone
#guard (decode "foo-bar" (manifest "foo-bar" "2021" "main.rs")).isSome

private def entry := ("pkg/src/main.rs",ascii "fn main() {}")
private def decl := ("pkg/Cargo.toml",manifest "example" "2021" "src/main.rs")
private def wrong := ("src/main.rs",ascii "fn main() { false }")
#guard check [wrong,decl,entry] ["pkg"] "example" == some .returnsUnit
#guard check [decl,wrong] ["pkg"] "example" == none
#guard check [decl,entry,entry] ["pkg"] "example" == none
#guard check [decl,entry,decl] ["pkg"] "example" == none
#guard check [decl,(entry.1,[256])] ["pkg"] "example" == none
#guard check [decl,(entry.1,wrong.2)] ["pkg"] "example" == some .invalid
#guard check [decl,(entry.1,ascii "fn main( {}")] ["pkg"] "example" == some .invalid
#guard classify (ascii "\tfn\nmain ( ) {return;}\r\n") == some .returnsUnit
#guard classify (ascii "fn main(){true}") == some .invalid
#guard classify (ascii "fnmain(){}") == none
#guard classify (ascii "fn ma in(){}") == none
#guard classify (ascii "fn main(){} fn helper(){}") == none
#guard classify (ascii "fn main(){false;}") == none
#guard classify (ascii "fn main(){}" ++ [255]) == none

end Independent.Cargo.Cases
