module

public import Gaussian.LSYCenteredGaussianFlowAssembly
import Gaussian.LSYDeformedNativeStochasticAssembly
import Gaussian.LSYDeformedNativeSolvedT2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Centered fixed-energy universality for regular Gaussian perturbations. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- `universalityperturbation2`: centered fixed-energy convergence for the original regular
Gaussian perturbations used by both manuscript universality results. -/
theorem gaussianFlowAtZero_lsy : GaussianFlowAtZero := by
  apply gaussianFlowAtZero_of_lsy_deformedNativeAreaRate
  intro d A hd hd₈ hA
  have hω₀ : d ≤ 1 := hd₈.le.trans (by norm_num)
  have hω₁ : 0 < d/10 := div_pos hd (by norm_num)
  have hSep : d/10 < d/3 := by linarith only [hd]
  exact lsyDeformedNativeAreaRate_of_stochastic hA hω₀ hω₁ hSep
    (lsyDeformedNativeStochasticAreaRate_of_solvedT2 hA hω₀ hω₁ hSep
      (lsyDeformedNativeSolvedT2AreaRate hA hω₀ hω₁ hSep))

end LevyProbe
