import RustCrateInputs

namespace Independent.RustItems.Tests
open Cargo (Files ascii)
open CrateInputs
set_option autoImplicit false

private def requests (s : String) := inspect (BuildOps.utf8 s)
private def root := "any/bin/start.rs"
private def basic : Files := [(root,ascii "pub mod a;"),("any/bin/a.rs",ascii "mod b;"),
  ("any/bin/a/b.rs",ascii "const S:&str=include_str!(\"../text\");"),("any/bin/text",ascii "x")]
private def list (fs : Files) := (graph fs root).map paths
private def explicit : Files :=
  [(root,ascii "#[path=\"first.rs\"] mod a;"),("any/bin/first.rs",ascii "mod b;"),
    ("any/bin/b.rs",[])]

#guard list basic == some ["any/bin/a.rs","any/bin/a/b.rs",root,"any/bin/text"]
#guard list basic == list basic.reverse
#guard list (("other/a.rs",[]) :: basic) == list basic
#guard (list (("any/bin/a/mod.rs",[]) :: basic)).isNone
#guard (list basic.tail).isNone
#guard (list basic.dropLast).isNone
#guard (list [(root,ascii "mod missing;")]).isNone
#guard (list [(root,ascii "mod a;mod a;"),("any/bin/a.rs",[])]).isNone
#guard (list [(root,ascii "#[path=\"start.rs\"] mod cycle;")]).isNone
#guard (list [(root,ascii "mod next;"),("any/bin/next/mod.rs",ascii "mod child;"),
    ("any/bin/next/child.rs",[])]).isSome
#guard list explicit == some ["any/bin/b.rs","any/bin/first.rs",root]
#guard (list (explicit.dropLast ++ [("any/bin/first/b.rs",[])])).isNone
#guard (list [(root,ascii "mod a;"),("any/bin/a.rs",ascii "#[path=\"file.rs\"] mod b;"),
      ("any/bin/file.rs",[])]).isSome
#guard (graph [(root,ascii "#[path=\"a.rs\"] mod m; #[path=\"a.rs\"] mod n;"),("any/bin/a.rs",[])]
  root).map (fun xs => xs.map (·.location.names)) == some [[],["m"],["n"]]
#guard requests "mod a; /* mod b; /*nested*/ */ // mod c;\npub(crate) mod d;" ==
  some {modules := [⟨"a",none⟩,⟨"d",none⟩]}
#guard requests "#![forbid(unsafe_code)] pub mod m;" == some {modules := [⟨"m",none⟩]}
#guard requests "#[path = \"ok.rs\"] pub(super) mod rename;" ==
  some {modules := [⟨"rename",some "ok.rs"⟩]}
#guard requests "r##\"mod fake;\"# mod nested;\"##; \"text \\\"mod inner;\"; mod real;" ==
  some {modules := [⟨"real",none⟩]}
#guard requests "fn f<'a>() { let _='}'; let _=b'{'; let _='\\''; } mod tail;" ==
  some {modules := [⟨"tail",none⟩]}
#guard requests "fn f(){ let _ = include_bytes!(\"any.bin\"); } mod inner {}" ==
  some {embeds := ["any.bin"]}
#guard (requests "#[cfg(test)] mod tests;").isNone
#guard (requests "#[cfg(test)] #[path=\"a.rs\"] mod a;").isNone
#guard (requests "mod a { mod inner; }").isNone
#guard (requests "include!(\"generated.rs\");").isNone
#guard (requests "include_str!(concat!(\"x\",\"y\"));").isNone
#guard (requests "/* nested /* a */").isNone
#guard (requests "r##\"text\"#").isNone
#guard (inspect [255]).isNone
#guard (inspect [256]).isNone

private def args := ["--crate-name","tool","--edition=2021","--crate-type=bin"]
private def opts := ["-C","opt-level=3","--extern","one=path=A","--cfg","feature=\"x\"",
  "-C","link-arg=-example=a","--extern","two=libr.rlib"]
#guard (decode (args ++ opts)).map Job.arguments == some (args ++ opts)
#guard (decode (args ++ opts)).map (fun j => externs j.options) ==
  some [("one","path=A"),("two","libr.rlib")]
#guard (decode (args ++ ["--bogus","x"])).isNone
#guard (decode (args ++ ["--extern","x="])).isNone
#guard (decode (args ++ ["--extern","=path"])).isNone
#guard (decode (args ++ opts ++ ["--extern","one=other"])).isNone
#guard (decode (args ++ ["-C"])).isNone
#guard (decode (args ++ ["--cfg",""])).isNone

end Independent.RustItems.Tests
