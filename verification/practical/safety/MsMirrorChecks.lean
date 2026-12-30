import MsFault
import MsContainers

namespace Practical.Memory.MirrorChecks
open Practical.Memory.Mirror
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

-- emission
#guard run [0,0,0,0,4] true == .success 22 &&
  run [0,0,0,0,4] false == .readFault &&
  run [1,3,0,2,4] false == .success 12 &&
  run [1,1,0,1,4] false == .readFault &&
  run [2,2,0,0,88] true == .success 22 &&
  run [0,0,1,2,102] true == .readFault

-- malformed
#guard run [] true == .gap && run [0,0,0,1,162] true == .gap &&
  run [3,0,0,0,0] true == .gap && run [1,4,0,0,1] true == .gap &&
  run [1,0,2,1,1] true == .gap && run [1,0,0,3,1] true == .gap &&
  run [1,2,1,0] true == .gap

open PartC Production Practical.Cleanup Program Cases
def span (n : Nat) : Inspect.Slice := ⟨issued Containers.left.1 1,0,n⟩
def scalar (n : Nat) :=
  measure 16 (beginAt empty {} (seq [one first,.action (.read first 0 n),free first])) none

-- widths
#guard Containers.load Containers.left.2 (span 0) == .gap &&
  Containers.load Containers.left.2 (span 2) == .gap &&
  Containers.load Containers.left.2 (span 1) == .success 11 &&
  scalar 0 == .gap && scalar 2 == .gap && scalar 1 == .success 2

-- badTag
#guard [[0,0,0,0],[1,4,0,0,0],[2,0,3,0],[3,0,4],[4,2,0,0,0,0],
    [5,0,9,0,0],[6,0,0,2],[7,0,0,4,0],[8,0,0,0,2],[9,1,0,3],[10]].all
  (fun xs => Containers.result xs true == .gap && Containers.result xs false == .gap)

end Practical.Memory.MirrorChecks
