import Brent.Generated.LWHKernelBlocks.K00
import Brent.Generated.LWHKernelBlocks.K01
import Brent.Generated.LWHKernelBlocks.K02
import Brent.Generated.LWHKernelBlocks.K03
import Brent.Generated.LWHKernelBlocks.K04
import Brent.Generated.LWHKernelBlocks.K05
import Brent.Generated.LWHKernelBlocks.K06
import Brent.Generated.LWHKernelBlocks.K07
import Brent.Generated.LWHKernelBlocks.K08
import Brent.Generated.LWHKernelBlocks.K09
import Brent.Generated.LWHKernelBlocks.K10
import Brent.Generated.LWHKernelBlocks.K11
import Brent.Generated.LWHKernelBlocks.K12
import Brent.Generated.LWHKernelBlocks.K13
import Brent.Generated.LWHKernelBlocks.K14
import Brent.Generated.LWHKernelBlocks.K15
import Brent.Generated.LWHKernelBlocks.K16
import Brent.Generated.LWHKernelBlocks.K17
import Brent.Generated.LWHKernelBlocks.K18
import Brent.Generated.LWHKernelBlocks.K19
import Brent.Generated.LWHKernelBlocks.K20
import Brent.Generated.LWHKernelBlocks.K21
import Brent.Generated.LWHKernelBlocks.K22
import Brent.Generated.LWHKernelBlocks.K23
import Brent.Generated.LWHKernelBlocks.K24
import Mathlib.Tactic.FinCases

/- Generated aggregation of the 197 kernel vectors (200 padded indices). -/
namespace Brent.LWH

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem kerBatch (q : Fin 25) (r : Fin 8) : kerCheckAt (Fin.ofNat 200 (q.val * 8 + r.val)) = true := by
  fin_cases q
  · exact kerSteps0 r
  · exact kerSteps1 r
  · exact kerSteps2 r
  · exact kerSteps3 r
  · exact kerSteps4 r
  · exact kerSteps5 r
  · exact kerSteps6 r
  · exact kerSteps7 r
  · exact kerSteps8 r
  · exact kerSteps9 r
  · exact kerSteps10 r
  · exact kerSteps11 r
  · exact kerSteps12 r
  · exact kerSteps13 r
  · exact kerSteps14 r
  · exact kerSteps15 r
  · exact kerSteps16 r
  · exact kerSteps17 r
  · exact kerSteps18 r
  · exact kerSteps19 r
  · exact kerSteps20 r
  · exact kerSteps21 r
  · exact kerSteps22 r
  · exact kerSteps23 r
  · exact kerSteps24 r

theorem kerChecked (i : Fin 200) : kerCheckAt i = true := by
  obtain ⟨⟨q, r⟩, rfl⟩ := (finProdFinEquiv (m := 25) (n := 8)).surjective i
  have hi : finProdFinEquiv (q, r) = Fin.ofNat 200 (q.val * 8 + r.val) := by
    apply Fin.ext
    change r.val + 8 * q.val = (q.val * 8 + r.val) % 200
    omega
  simpa only [hi] using kerBatch q r

end Brent.LWH
