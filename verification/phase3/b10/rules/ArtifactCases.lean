import ArtifactCertificate
import ArtifactDelivery

namespace Production.Standard.Final.Binding.ArtifactCheck.Tests
open Boundary Boundary.Contracts Provision
open Independent.Cargo (ascii)
open Independent.RustStatic (Binding)
set_option autoImplicit false

private def host : Kit :=
  ⟨("macos","arm64"),[("tool",[0])],[("api",[1])],[("MODE","local")]⟩
private def library : Independent.RustStatic.Origin := ⟨"support","lib.x","lib.rs",[]⟩
private def deps : PackageOps.Static.Origins := fun _ _ => [library]
private def main := "fn main(){std::process::exit(support::entry());}"
private def job (body : String) : Crate :=
  ⟨"app.rs",[("app.rs",ascii main),("lib.rs",ascii body)],
   ["--crate-name","app","--edition=2021","--crate-type=bin","--extern","support=lib.x"],[]⟩
private def a := job "pub fn entry()->i32{3i32}"
private def b := job "pub fn entry()->i32{4i32}"
private def wrong := job "pub fn entry()->bool{true}"
private def unknown := job "pub fn entry(x:i32)->i32{x}"
private def key (c : Crate) := inputs deps .offline c.files host c
private def run (c : Crate) (ev : Evidence) := verify deps .offline c.files host c ev
private def name : Binding := ⟨["support"],"entry"⟩
private def body (i : Nat) : Claim := .body
  [⟨⟨[],"main"⟩,.unit,.call name,.exit⟩,⟨name,.int32,.number i,.value⟩]
private def ok : Evidence := ⟨key a,body 3⟩
private def mismatch : Claim := .error (.mismatch ⟨[],"main"⟩ .int32 .boolean)

-- The caller text and names alone cannot distinguish these artifacts.
#guard run a ok
#guard run b ⟨key b,body 4⟩
#guard !run b ok
#guard !run b ⟨key b,body 3⟩
#guard !run a ⟨key a,.body [⟨⟨[],"main"⟩,.unit,.call name,.exit⟩]⟩
#guard !run a ⟨key a,mismatch⟩
#guard run wrong ⟨key wrong,mismatch⟩
#guard !run wrong ⟨key wrong,body 3⟩
#guard !run wrong ⟨key wrong,.error .entry⟩
#guard !run unknown ⟨key unknown,body 3⟩
#guard !run unknown ⟨key unknown,mismatch⟩

-- Even settings that leave this fragment's normalized program exactly
-- the same must invalidate a receipt for another job.
#guard !verify deps .source a.files host a ok
#guard !verify deps .offline [] host a ok
#guard !verify deps .offline a.files {host with host := ("linux","arm64")} a ok
#guard !verify deps .offline a.files {host with tools := []} a ok
#guard !verify deps .offline a.files {host with sdk := []} a ok
#guard !verify deps .offline a.files {host with environment := []} a ok
#guard !verify deps .offline a.files host {a with root := "lib.rs"} ok
#guard !verify deps .offline a.files host {a with files := a.files ++ [("generated.rs",[])]} ok
#guard !verify deps .offline a.files host {a with flags := a.flags ++ ["-C","opt-level=3"]} ok
#guard !verify deps .offline a.files host {a with environment := [("LOG","1")]} ok
#guard !verify (fun _ _ => [{library with cfg := ["other"]}]) .offline a.files host a ok
#guard !verify (fun _ _ => [library,library]) .offline a.files host a ok
#guard !verify (fun _ _ => []) .offline a.files host a ok

end Production.Standard.Final.Binding.ArtifactCheck.Tests
