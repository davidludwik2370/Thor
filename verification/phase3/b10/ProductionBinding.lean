import HostRust
import TargetOdin
import P3FinalStatement

namespace Production.Standard.Final.Binding
set_option autoImplicit false

-- Parameters of the external language theory, fixed by the deployment
-- and language standards before any observer or proof is chosen. No
-- provider, compiler success, revision, or Thor judgment is an input.
structure Imports where
  host : Provisioning
  rust : Rust.Primitives
  odin : Odin.Primitives

noncomputable def documented (e : Imports) : ReferenceRules :=
  ⟨deploy e.host,Rust.language e.rust,Odin.language e.odin⟩

end Production.Standard.Final.Binding
