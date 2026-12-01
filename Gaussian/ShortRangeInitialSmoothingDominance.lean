module

public import Gaussian.TruncatedCauchyGridProfile
public import Gaussian.ShortRangeCutoffAdjacency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Direct comparison of a near smoothing entry with the actual masked conductance. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- A Cauchy-width rigidity error at the destination is enough for a
near smoothing weight to be bounded by order `time` times the true
pair conductance. Very small particle gaps cause no loss in the bound. -/
theorem sampledTruncatedCauchyKernel_le_shortRangeIndexRate
    {n left right radius : ℕ} {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (origin : ℝ) {mesh scale : ℝ} (hMesh : 0 < mesh) (hNormalize : scale = (density : ℝ) * mesh)
    (z : Fin n → ℝ) {i j : Fin n} (hAdjacent : shortRangeIndexAdjacent left right radius i j)
    (hGap : z i ≠ z j)
    (hRigid : |z j - flatParticleGrid origin mesh j| ≤ Real.pi * (density : ℝ) * (time : ℝ)) :
    sampledTruncatedCauchyKernel time density cutoff origin mesh z i j ≤
      (2 * (time : ℝ) * Real.exp (2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ))) *
        shortRangeIndexRate left right radius scale z i j := by
  let γ := Real.pi * (density : ℝ) * (time : ℝ)
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let x := z i - flatParticleGrid origin mesh j
  let d := z i - z j
  have hγ : 0 < γ := by unfold γ; positivity
  have hd : 0 < d^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hGap)
  have hAbs : |d| ≤ |x| + γ := by
    have h := abs_sub_le (z i) (flatParticleGrid origin mesh j) (z j)
    rw [abs_sub_comm (flatParticleGrid origin mesh j) (z j)] at h
    exact h.trans (add_le_add le_rfl hRigid)
  have hSq : d^2 ≤ 2 * (x^2 + γ^2) := by
    have h := (sq_le_sq₀ (abs_nonneg d) (by positivity : 0 ≤ |x| + γ)).mpr hAbs
    nlinarith only [h,sq_abs d,sq_abs x,sq_nonneg (|x| - γ)]
  have hCoeff : 0 ≤ (mesh * Real.exp u) * (Real.pi⁻¹ * γ) := by positivity
  have hDenom : 0 < x^2 + γ^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hγ)
  have h := truncatedCauchyLebesgueDensity_le_cauchyPDF hTime hDensity hCutoff x
  change truncatedCauchyLebesgueDensity time density cutoff x ≤ Real.exp u * cauchyPDFReal 0 (Real.toNNReal γ) x at h
  rw [cauchyPDFReal_def,sub_zero,Real.coe_toNNReal _ hγ.le] at h
  change mesh * truncatedCauchyLebesgueDensity time density cutoff x ≤
    (2 * (time : ℝ) * Real.exp u) * shortRangeIndexRate left right radius scale z i j
  rw [shortRangeIndexRate,ite_eq_left hAdjacent,← mul_assoc,← div_eq_mul_inv]
  apply (le_div_iff₀ hd).mpr
  calc
    _ ≤ (mesh * (Real.exp u * (Real.pi⁻¹ * γ * (x^2 + γ^2)⁻¹))) * d^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hMesh.le) hd.le
    _ = ((mesh * Real.exp u) * (Real.pi⁻¹ * γ)) * (d^2 / (x^2 + γ^2)) := by simp only [div_eq_mul_inv]; ring
    _ ≤ ((mesh * Real.exp u) * (Real.pi⁻¹ * γ)) * 2 :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hDenom).mpr hSq) hCoeff
    _ = _ := by
      rw [hNormalize]
      unfold γ
      field_simp [Real.pi_pos.ne']

end LevyProbe
