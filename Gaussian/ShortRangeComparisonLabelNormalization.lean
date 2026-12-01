module

public import Gaussian.TruncatedCauchyGridProfile
public import Gaussian.TruncatedCauchyLabelDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact normalization of the physical cutoff profile at signed ranks. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped NNReal

namespace LevyProbe

/-- The native endpoint's physical mesh profile is the label density
sampled at the signed gap, with the expected factor `1/n`. The origin
cancels for every source and observation rank. -/
theorem shortRangeComparison_label_normalization
    {n : ℕ} (origin : ℝ) (i a : Fin n) {time density cutoff : ℝ≥0} (hρ : 0 < density) :
    let N := (n:ℝ)
    let mesh := (N*(density:ℝ))⁻¹
    mesh*truncatedCauchyLebesgueDensity time density cutoff
      (flatParticleGrid origin mesh i-flatParticleGrid origin mesh a) =
      N⁻¹*truncatedCauchyLabelDensity time density cutoff (((i.val:ℝ)-(a.val:ℝ))/N) := by
  intro N mesh
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hρ₀ : 0 < (density:ℝ) := hρ
  rw [mesh_mul_truncatedCauchyLebesgueDensity_eq_label hρ N]
  congr 2
  rw [show flatParticleGrid origin mesh i-flatParticleGrid origin mesh a =
      ((i.val:ℝ)-(a.val:ℝ))*mesh by unfold flatParticleGrid; ring]
  unfold mesh
  field_simp [hN.ne',hρ₀.ne']

end LevyProbe
