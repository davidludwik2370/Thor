import RustBuildSyntax

namespace Independent.BuildScript.Tests
open Cargo (Files ascii)
open Cargo.Inputs (Env)
open BuildOps
set_option autoImplicit false

private def env : Env := [("CC","tool"),("F_Z","é"),("OTHER","ignored"),("F_A","1")]
private def q : Query := ⟨"CC","missing tool",["info"],"no process","bad status"⟩
private def spec : Script where
  walk := ⟨"visit","root","end","list","entry","ext"⟩
  first := .line [.raw "begin"]
  block := ⟨"paths",["../doc"],[⟨"lib","txt","no library"⟩]⟩
  hash := "state"
  feeds := [.files "path" "watch=" "no data" 0,.variables "n" ["CC","NO"] 1,
    .matching "props" "key" "value" "F_" 2,.query "answer" q]
  result := "formatted"
  byte := "b"
  label := "result="
private def source := ascii (String.intercalate " " spec.tokens)
private def fs : Files := [("pkg/lib/1.txt",[255]),("pkg/lib/2.txt",[0,10]),
  ("doc",ascii "line\n"),("pkg/lib/ignored",[])]
private def first := ascii "begin\nwatch=../doc\n"
private def written := first ++ ascii "watch=lib/1.txt\nwatch=lib/2.txt\n"
private def expected := ascii "../doc" ++ [0] ++ ascii "line\n" ++ [0] ++
  ascii "lib/1.txt" ++ [0,255,0] ++ ascii "lib/2.txt" ++ [0,0,10,0] ++
  ascii "CC" ++ [1] ++ ascii "tool" ++ [1] ++ ascii "NO" ++ [1,1] ++
  ascii "F_A" ++ [2,49,2] ++ ascii "F_Z" ++ [2,195,169,2] ++ [10,255,10]
private def host : Host where
  output exe args := if exe == "tool" && args == ["info"] then some ⟨true,[10,255,10]⟩ else none
  digest input := if input == expected then List.replicate 32 241 else []
private def check (disk := fs) (vars := env) (services := host) :=
  run spec source disk ["pkg"] false vars services
private def ok := some (⟨written ++ ascii ("result=" ++ String.join (List.replicate 32 "f1") ++ "\n"),
  none⟩ : Report)

#guard check fs == ok
#guard check fs.reverse env.reverse == ok
#guard check (("new",[]) :: fs) == ok
#guard check fs (("NO","") :: env) == ok
#guard check fs (("OTHER2","other") :: env) == ok
#guard (check fs (("F_B","other") :: env)).isNone
#guard (check fs (("CC","wrong") :: env)).isNone
#guard (check fs (("N=V","") :: env)).isNone
#guard (check fs (("N","\x00") :: env)).isNone
#guard (check (("pkg/lib/3.txt",[]) :: fs)).isNone
#guard (check (fs.map fun (p,v) => (p,if p == "doc" then [0] else v))).isNone
#guard check [] == some ⟨ascii "begin\n",some (.directory "no library" .openDir)⟩
#guard check (fs.filter (·.1 != "doc")) == some ⟨first,some (.read "no data" "../doc")⟩
#guard check fs env {host with unreadable := (· == "pkg/lib/1.txt")} ==
  some ⟨first ++ ascii "watch=lib/1.txt\n",some (.read "no data" "lib/1.txt")⟩
#guard check fs [] == some ⟨written,some (.missing "missing tool")⟩
#guard check fs env {host with output := fun _ _ => none} ==
  some ⟨written,some (.spawn "no process")⟩
#guard check fs env {host with output := fun _ _ => some ⟨false,[]⟩} ==
  some ⟨written,some (.status "bad status")⟩
#guard check fs env {host with writeLimit := some 0} == some ⟨[],some .write⟩
#guard check fs env {host with writeLimit := some 8} == some ⟨ascii "begin\nwa",some .write⟩
#guard check fs env {host with writeLimit := some (written.length+2)} ==
  some ⟨written ++ ascii "re",some .write⟩
#guard check fs env {host with writeLimit := some 500} == ok
#guard (check fs env {host with digest := fun _ => List.replicate 31 0}).isNone
#guard (check fs env {host with digest := fun _ => List.replicate 32 256}).isNone
#guard !({spec with feeds := spec.feeds ++ [.files "path" "" "" 0]} : Script).ok
#guard !({spec with feeds := [.variables "state" ["A"] 1]} : Script).ok
#guard !({spec with feeds := [.query "answer" {q with args := []}]} : Script).ok
#guard !({spec with label := "result={}"} : Script).ok
#guard !({spec with block := {spec.block with var := "visit"}} : Script).ok
#guard !({spec with first := .bind "visit" (.lit "other")} : Script).ok
#guard hex [0,1,15,16,171,255] == "00010f10abff"

end Independent.BuildScript.Tests
