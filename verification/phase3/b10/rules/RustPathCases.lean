import RustPathSyntax

namespace Independent.RustPaths.Tests
open Independent.Cargo (Files ascii)
set_option autoImplicit false

private def fs : Files := [("p/src/z.rs",[1]),("p/src/d.rs",[2]),("p/src/d/k.rs",[3]),
  ("p/src/d/.rs",[]),("p/src2/extra.rs",[]),("p/src/d/ignore.RS",[]),("p/data/x.json",[4]),
  ("p/src/d/file.old.rs",[]),("p/src/dir.rs/image.png",[]),("doc/info",[5])]
private def code : Scan := ⟨"src","rs","reading source"⟩
private def data : Scan := ⟨"data","json","reading data"⟩

private def listing (fs : Files) (windows : Bool) (seeds : List String)
    (scans : List Scan) : Option (List String) := do
  let .ready xs ← select fs {} windows ["p"] seeds scans | none
  return xs.map (·.spelling)

#guard extension ".rs" == none
#guard extension "..rs" == some "rs"
#guard extension "a.b.rs" == some "rs"
#guard extension "a." == some ""
#guard extension "rs" == none
#guard listing fs false ["../doc/info",".leading","x"] [code,data] ==
  some ["../doc/info",".leading","data/x.json","src/d/file.old.rs","src/d/k.rs","src/d.rs","src/z.rs","x"]
#guard listing fs true ["../doc/info","src/d.rs"] [code] ==
  some ["../doc/info","src\\d\\file.old.rs","src\\d\\k.rs","src/d.rs","src\\d.rs","src\\z.rs"]
#guard listing fs.reverse false [] [data,code] == listing fs false [] [code,data]
#guard listing fs false ["a","a"] [data,data] == some ["a","a","data/x.json","data/x.json"]
#guard ((seed ["p"] "../doc/info").bind (contents fs)) == some [5]
#guard ((seed ["p"] "../doc/info").bind (contents [])) == none
#guard (seed ["p"] "../../file").isNone
#guard (seed ["p"] "/file").isNone
#guard (seed ["p"] "dir/../file").isNone
#guard (select (fs ++ fs) {} false ["p"] [] [code]).isNone
#guard (select (("p/src",[]) :: fs) {} false ["p"] [] [code]).isNone
#guard (select fs {directories := ["p/src/z.rs/inner"]} false ["p"] [] [code]).isNone
#guard select [] {} false ["p"] [] [code] == some (.failed "reading source" .openDir)
#guard select [] {directories := ["p/src"]} false ["p"] [] [code] == some (.ready [])
#guard select fs {failure := fun _ => some .fileType} true ["p"] [] [code] ==
  some (.failed "reading source" .fileType)
#guard select fs {failure := fun x => if x == ["p","data"] then some .nextEntry else none}
  false ["p"] [] [code,data] == some (.failed "reading data" .nextEntry)

private def walker : Walker := ⟨"visit","path","suffix","out","row","s"⟩
private def block : ListBlock := ⟨"v",["x"],[code]⟩
private def src := "let mut v=vec![PathBuf::from(\"x\")]; visit(Path::new(\"src\"),\"rs\",&mut v).expect(\"reading source\"); v.sort();"
private def check (s : String) := runBlock fs {} false ["p"] [] walker block (ascii s)
#guard (check (src ++ " tail")).map Prod.snd == some (ascii " tail")
#guard (check (src.replace "visit" "visit2")).isNone
#guard (check (src.replace "src" "src2")).isNone
#guard (check (src.replace "&mut v" "&mut w")).isNone
#guard (check (src.replace "v.sort();" "")).isNone
#guard (runBlock fs {} false ["p"] ["visit"] walker block (ascii src)).isNone
#guard !({walker with item := "suffix"} : Walker).ok

end Independent.RustPaths.Tests
