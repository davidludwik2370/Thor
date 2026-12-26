import CargoSelection

namespace Independent.Cargo.Inputs.Tests
set_option autoImplicit false

def darwin : Facts := ⟨"macos","",.unix⟩
def unix : Facts := ⟨"linux","gnu",.unix⟩
def msvc : Facts := ⟨"windows","msvc",.windows⟩
def gnu : Facts := ⟨"windows","gnu",.windows⟩

def build := "[build]\nrustflags = [\"--cfg\", \"fallback\"]\n"
def apple := "[target.'cfg(all(target_os = \"macos\", target_env = \"\"))']\nrustflags = [\"--cfg\", \"apple\"]\n"

def effective (config : String) (env : Env) (t := darwin) :=
  (settings (ascii config)).bind (flags t · env)

def cli : Env := [("CARGO_BUILD_RUSTFLAGS","--cfg command")]
def rust : Env := [("RUSTFLAGS","--cfg rust")]
def encoded : Env := [("CARGO_ENCODED_RUSTFLAGS","--cfg" ++ String.singleton (Char.ofNat 31) ++ "encoded")]

-- Compared with the local cargo check -vv argument vectors.
#guard effective build [] == some ["--cfg","fallback"]
#guard effective build cli == some ["--cfg","fallback","--cfg","command"]
#guard effective (build ++ apple) [] == some ["--cfg","apple"]
#guard effective (build ++ apple) cli == some ["--cfg","apple"]
#guard effective (build ++ apple) rust == some ["--cfg","rust"]
#guard effective (build ++ apple) (encoded ++ rust) == some ["--cfg","encoded"]
#guard effective (build ++ apple) [("RUSTFLAGS","")] == some []
#guard effective (build ++ apple) [("CARGO_ENCODED_RUSTFLAGS","")] == some []
#guard effective (build ++ apple) [] unix == some ["--cfg","fallback"]
#guard effective apple [] ⟨"macos","other",.unix⟩ == some []
#guard effective "[build]\nrustflags = \"unknown\"" [] == none
#guard effective apple (rust ++ rust) == none
#guard effective apple [("CARGO_BUILD_TARGET","cross")] == none
#guard effective apple [("CARGO_TARGET_A_RUSTFLAGS","x")] == none

#guard effective apple [("CARGO_PROFILE_RELEASE_LTO","false")] == none
#guard releaseFlags [] == some ["-C","opt-level=3","-C","strip=debuginfo"]
#guard releaseFlags ["lto = \"fat\"","codegen-units = 4","strip = \"symbols\""] ==
  some ["-C","opt-level=3","-C","lto=fat","-C","codegen-units=4","-C","strip=symbols"]
#guard (releaseFlags ["lto = \"thin\"","codegen-units = 0","strip = \"symbols\""]).isNone
#guard (releaseFlags ["debug = true"]).isNone

#guard compatible "1" "1.2.3" && !compatible "1" "2.0.0"
#guard compatible "0.4.6" "0.4.8" && !compatible "0.4.6" "0.5.0"
#guard compatible "0.2" "0.2.78" && !compatible "0.2" "0.3.0"
#guard compatible "0.0.2" "0.0.2" && !compatible "0.0.2" "0.0.3"
#guard compatible "1.2.9" "1.3.0" && !compatible "1.2.9" "1.2.8"
#guard !compatible "=1.2.3" "1.2.4" && compatible "=1.2.3" "1.2.3"
#guard !compatible "2.0" "2.0.0-rc" && !compatible "01" "1.0.0"
#guard (dependency "utility = { version = \"1\", features = [\"a\", \"b\"] }" true none) ==
  some ⟨"utility","1",true,["a","b"],true,none⟩
#guard (dependency "utility = { version = \"1\", optional = true }" true none).isNone

private def graph : List Locked :=
  [⟨"widget","1.0.0",some "a",[]⟩,⟨"widget","1.1.0",some "b",[]⟩]
private def root (v : Option String) : Locked := ⟨"host","0.2.0",none,[⟨"widget",v⟩]⟩
private def pkg : Package := ⟨"host","0.2.0","2021","1.81","support","bin","src/tool.rs",
  [⟨"widget","1",false,["z"],false,none⟩],[]⟩
#guard (bindRoot pkg (root none :: graph)).isNone
#guard (bindRoot pkg (root (some "1.0.0") :: graph)).map (fun bs => bs.map (·.resolved.release)) ==
  some ["1.0.0"]
#guard (bindRoot pkg (root (some "1.2.0") :: graph)).isNone
#guard (bindRoot {pkg with dependencies := []} (root (some "1.0.0") :: graph)).isNone
#guard (bindRoot {pkg with release := "0.1.0"} (root (some "1.0.0") :: graph)).isNone
#guard (bindRoot pkg (root (some "1.0.0") :: root (some "1.1.0") :: graph)).isNone
#guard (parseLock (ascii "version = 4\n[[package]]\nname = \"p\"\nversion = \"1.0.0\"\ndependencies = [\n \"missing\",\n]")).isNone
#guard (parseLock (ascii "version = 3\n[[package]]\nname = \"p\"\nversion = \"1.0.0\"\n")).isNone

private def minimal : String :=
  "[package]\nname = \"host\"\nversion = \"0.2.0\"\nedition = \"2021\"\nrust-version = \"1.81\"\npublish = false\n" ++
  "[lib]\nname = \"support\"\n[[bin]]\nname = \"runner\"\npath = \"tools/go.rs\"\n"
private def locked := "version = 4\n[[package]]\nname = \"host\"\nversion = \"0.2.0\"\n"
private def selectTest (n : Option String) (toml := minimal) :=
  plan darwin [] ["sub","pkg"] n true none (ascii toml) (ascii locked) (ascii apple)

#guard (selectTest (some "runner")).map (·.binary) == some "sub/pkg/tools/go.rs"
#guard (selectTest none).map (·.library) == some "sub/pkg/src/lib.rs"
#guard (selectTest (some "host")).isNone
#guard (selectTest none (minimal.replace "tools/go" "../escape")).isNone
#guard (selectTest none (minimal ++ "[unknown]")).isNone
#guard (selectTest none (minimal ++ "[dependencies]\nwidget = \"1\"\nwidget = \"2\"")).isNone
#guard (selectTest none (minimal ++ "[dependencies]\nwidget = \"1\"")).isNone
#guard (selectTest none (minimal ++ "[target.'cfg(windows)'.dependencies]\nwidget = \"1\"")).isNone

end Independent.Cargo.Inputs.Tests
