import P3FinalStation

namespace Production.Standard.Final
set_option autoImplicit false

/- Fix the external installation independently of Thor's behavior.
   The site supplies equipment and support, the tools supply inherited
   operations, Odin and Cargo, and the platform supplies machine steps.
   This is the proposition for that installation. It neither selects an
   installation witnessing success nor asserts that all machines work.
   Both source coverage and correctness of the pinned revision are owed. -/
def Shipped (i : Installation) : Prop :=
  Claim (sourceFor i) (reviewedStation i)

end Production.Standard.Final
