module

public import Gaussian.NativeIsotropicLaw
import all Reduction

/-! Complete delocalization in the bulk interval. -/

@[expose] public section

open Set

namespace LevyProbe

/-- `mestimategijestimate`: the Gaussian entry estimate in the manuscript window. -/
theorem gaussianEntryEstimate : GaussianEntryEstimate :=
  gaussianEntryEstimate_of_isotropic isotropicGaussianLaw

/-- `eigenvectors12`: Theorem 2.4(1), with the original assumptions. -/
theorem alpha12_delocalization {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (law : EntryLaw α)
    (lo hi : ℝ) (hK : lo ≤ hi) (h0 : 0 ∉ Icc lo hi) :
    Delocalized (levySequence law) (Icc lo hi) :=
  reduceAlpha12Delocalized isotropicGaussianLaw hα₁ hα₂ law lo hi hK h0

end LevyProbe
