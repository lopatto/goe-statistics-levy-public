module

public import Gaussian.ShortRangeComparisonCauchyProfile
public import Gaussian.ShortRangeComparisonCauchyNorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform global spatial derivatives of the actual shifted cutoff profile. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The global derivative envelopes of all orders hold for the actual
cutoff profile with constants depending only on a lower density bound,
the peak envelope, and the normalized mass bound. -/
theorem abs_shortRangeKernelCauchyComparisonProfile_spatial_le
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (left right large : ℕ) {scale amplitude : ℝ} (hScale : 0 ≤ scale) (hAmplitude : 0 ≤ amplitude)
    (source : Fin n) (origin : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {densityLower : ℝ} (hDensityLower : 0 < densityLower) (hDensityLo : densityLower ≤ (density : ℝ))
    {s₀ s₁ t L mass W : ℝ} (h₀ : 0 < s₀) (h₁ : 0 < s₁) (hs₁ : s₁ ∈ Icc start last) (ht : s₁ ≤ t)
    (hW : 0 ≤ W) (hMass : mesh * amplitude ≤ mass)
    (hClock : 2 * (t - s₁ + s₀) * (density : ℝ) / (cutoff : ℝ) * (Real.pi + 1) ≤ L)
    (hGrid : mesh ≤ Real.pi * (density : ℝ) * (t - s₁ + s₀))
    (ω : Ω)
    (hPeak : ∀ i, shortRangeComparisonKernelWeight path left right large scale amplitude source s₁ ω i ≤ W / s₁)
    (k : ℕ) (x : ℝ) :
    let age := t - s₁ + s₀
    let base := Real.pi * densityLower
    let K := 4 * (3 * Real.exp L * ((k.factorial : ℝ) / base^k)) *
      max (2 * W) (mass / (Real.pi * base))
    |truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh)
      (fun ψ j => mesh * shortRangeComparisonKernelWeight path left right large scale amplitude source s₁ ψ j)
      density cutoff s₀ s₀ s₁ 0 k t ω x| ≤ K / ((t + s₁) * age^k) := by
  intro age base K
  let w := shortRangeComparisonKernelWeight path left right large scale amplitude source s₁ ω
  let baseActual := Real.pi * (density : ℝ)
  have hW₁ := shortRangeComparisonKernelWeight_nonneg_sum path left right large hScale hAmplitude source hs₁ ω
  have hSum : mesh * (∑ j, w j) ≤ mass := by
    rw [show (∑ j, w j) = amplitude from hW₁.2]
    exact hMass
  have hMass₀ : 0 ≤ mass := (mul_nonneg hMesh hAmplitude).trans hMass
  have hBase : 0 < base := mul_pos Real.pi_pos hDensityLower
  have hBaseActual : base ≤ baseActual := mul_le_mul_of_nonneg_left hDensityLo Real.pi_pos.le
  have hTime₀ : 0 < t + s₁ := add_pos (h₁.trans_le ht) h₁
  have hAge : 0 < age := by dsimp only [age]; linarith only [ht,h₀]
  rw [shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right large scale amplitude source origin mesh
    hDensity hCutoff h₀ ht ω k x]
  refine (abs_iteratedDeriv_truncatedCauchyGridSmoothing_le_shiftedTime hDensity hCutoff h₀ h₁ ht hClock
    origin hMesh hGrid w hW₁.1 hW hMass₀ hPeak hSum k x).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  change 4 * (3 * Real.exp L * ((k.factorial : ℝ) / baseActual^k)) *
    max (2 * W) (mass / (Real.pi * baseActual)) ≤ K
  unfold K
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left _ (by positivity)) (by norm_num)
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hBase k)
      (pow_le_pow_left₀ hBase.le hBaseActual k)
  · exact max_le_max le_rfl (div_le_div_of_nonneg_left hMass₀ (mul_pos Real.pi_pos hBase)
      (mul_le_mul_of_nonneg_left hBaseActual Real.pi_pos.le))

end LevyProbe
