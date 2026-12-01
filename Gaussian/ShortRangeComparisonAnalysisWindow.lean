module

public import Gaussian.ShortRangeComparisonActualPathData
public import Gaussian.ShortRangeKernelPrefix
public import Gaussian.AdditiveDriftWindowForcing

/-! The comparison window uses the same shortened solution and the same selected evolution. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped NNReal

namespace LevyProbe

/-- Restricting the analysis horizon preserves the exact shortened
drift equation with the restricted Brownian and exterior-force paths. -/
theorem AdditiveDriftWindowSolves.shortRange_comparison_restrict
    {n : ℕ} {U T : ℝ≥0} (hUT : U ≤ T) (J : Fin n → Finset (Fin n)) (N : ℝ)
    {initial : Fin n → ℝ} {W F X : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeMaskedDysonRepulsion J N)
      initial (W+dysonWindowSignalPrimitive (NNReal.coe_nonneg T) F) X) :
    let h := NNReal.coe_le_coe.mpr hUT
    AdditiveDriftWindowSolves (NNReal.coe_nonneg U) (shortRangeMaskedDysonRepulsion J N) initial
      (restrictDysonWindowPath h W+dysonWindowSignalPrimitive (NNReal.coe_nonneg U) (restrictDysonWindowPath h F))
      (restrictDysonWindowPath h X) := by
  intro h
  have hEq : restrictDysonWindowPath h (W+dysonWindowSignalPrimitive (NNReal.coe_nonneg T) F) =
      restrictDysonWindowPath h W+restrictDysonWindowPath h (dysonWindowSignalPrimitive (NNReal.coe_nonneg T) F) :=
    rfl
  have hShort := hX.restrict (NNReal.coe_nonneg U) h
  rw [hEq,restrict_dysonWindowSignalPrimitive (NNReal.coe_nonneg U) h] at hShort
  exact hShort

/-- The finite kernel used for the smaller comparison interval is
exactly the finite kernel of the full shortened solution at those
same dates. -/
theorem shortRange_selected_kernel_eq_analysis_window
    {n : ℕ} {U T : ℝ≥0} (hUT : U ≤ T)
    (X : DysonWindowPath n T) (hX : X ∈ shortRangeDistinctParticlePaths n 0 T)
    (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) (U:ℝ)) (ht : t ∈ Icc s (U:ℝ)) (i j : Fin n) :
    let Y := restrictDysonWindowPath (NNReal.coe_le_coe.mpr hUT) X
    shortRangeRatePathKernel (shortRangeParticleRatePath left right radius scale X) s t i j =
      shortRangeRatePathKernel (shortRangeParticleRatePath left right radius scale Y) s t i j := by
  intro Y
  have hU : (U:ℝ) ≤ T := NNReal.coe_le_coe.mpr hUT
  have hY : Y ∈ shortRangeDistinctParticlePaths n 0 U := by
    intro u
    exact hX ⟨u.val,Icc_subset_Icc_right hU u.property⟩
  rw [← shortRangeMeasurableParticleKernel_apply left right radius hScale X ⟨hs.1,ht.1,ht.2.trans hU⟩ i j,
    ← shortRangeMeasurableParticleKernel_apply left right radius hScale Y ⟨hs.1,ht.1,ht.2⟩ i j]
  exact shortRangeMeasurableParticleKernel_eq_of_prefix hU left right radius hScale X Y hX hY
    hs ht (fun _ _ => rfl) i j

end LevyProbe
