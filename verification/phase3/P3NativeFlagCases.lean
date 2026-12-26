import P3NativeFlags
import P3RoutingCases

namespace Production.Delivery.Routing.Flags.Tests
open PartC
open ThorShipPlan (Action)
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def minimal : Inputs := {runtime := "/src/runtime",installed := "/bin/runtime",output := "/out/exe"}
def config : Inputs := {minimal with
  roots := [("project","/gen"),("thor","/src/runtime"),("stable","/other")],
  foreignRoots := [("assets","/folder with spaces=a")]}
def image (act : Action) (flags : List String) : Image :=
  ⟨.directory "/out",⟨"/src","/odin",ThorShipPlan.name act,flags,[]⟩,act⟩

-- No host-specific option, even when a publishing adapter would have
-- supplied one. Keep the order and all user duplicates.
def opts := ["-define:key=a=b","-keep-executable","-collection:old=/x",
  "-define:key=a=b","-json-errors","-debug","-keep-temp-files"]
example : select "linux" (image .build opts) {config with published := some ["-other"]} =
    ["-define:key=a=b","-define:key=a=b","-debug","-keep-temp-files",
     "-collection:project=/gen","-collection:thor=/bin/runtime",
     "-collection:stable=/other","-collection:assets=/folder with spaces=a"] := by decide +kernel
example : select "linux" (image .publish opts) {config with published := some ["-other"]} =
    ["-other"] := by decide +kernel
example : select "linux" (image .strip opts) minimal =
    ["-define:key=a=b","-define:key=a=b","-debug"] := by decide +kernel
example : roots {config with support := some "stable"} =
    ["-collection:project=/gen","-collection:thor=/other","-collection:stable=/other",
     "-collection:assets=/folder with spaces=a"] := by decide +kernel

def checks := ["-vet","-strict-style","-vet-unused","-define:s=-vet","-warnings-as-errors"]
example : select "linux" (image .vet checks) minimal = checks := by decide +kernel
example : select "linux" (image .vet checks) {minimal with policyChecked := true} =
    ["-define:s=-vet","-warnings-as-errors"] := by decide +kernel
example : select "darwin" (image .vet ["-debug"]) minimal = ["-debug"] := by decide +kernel
example : select "darwin" (image .build ["-debug"]) minimal =
    ["-sanitize:address","-use-single-module","-debug"] := by decide +kernel
example : select "darwin" (image .run ["-debug","-use-separate-modules"]) minimal =
    ["-sanitize:address","-debug","-use-separate-modules"] := by decide +kernel
example : select "darwin" (image .build ["-debug","-target:linux_amd64"]) minimal =
    ["-debug","-target:linux_amd64"] := by decide +kernel
example : select "darwin" (image .build ["-debug","-build-mode:obj"]) minimal =
    ["-debug","-build-mode:obj"] := by decide +kernel
example : select "darwin" (image .run ["-debug"]) {minimal with noSanitize := true} =
    ["-debug"] := by decide +kernel
example : select "darwin" (image .run ["-sanitize:address"]) {minimal with noSanitize := true} =
    ["-use-single-module","-sanitize:address"] := by decide +kernel

example : quote "a\\b\"c" = "\"a\\\\b\\\"c\"" := by decide +kernel

def old := ["-debug","-extra-linker-flags:first","-extra-linker-flags:last"]
example : select "darwin" (image .run old) {minimal with clangResource := some "/A B"} =
    ["-sanitize:address","-use-single-module","-extra-linker-flags:last -resource-dir=\"/A B\"",
     "-debug"] := by decide +kernel
example : select "darwin" (image .run ("-linker:lld"::old)) {minimal with clangResource := some "/A B"} =
    ["-sanitize:address","-use-single-module","-linker:lld"] ++ old := by decide +kernel

def integration : Integration := ⟨fun _ _ => minimal,fun _ _ _ _ => ⟨.accepted,[]⟩⟩
-- At the actual input to the sender, user fields are selected from the
-- serialized image. The adapter has no field for an ordinary flag list.
example : (options integration host (Routing.Tests.image "vet" checks)).flags = checks := by
  simp only [options,parse,Routing.Tests.image,Start.decode,List.cons_append,
    List.nil_append,Options.decodeExact]
  decide +kernel

end Production.Delivery.Routing.Flags.Tests
