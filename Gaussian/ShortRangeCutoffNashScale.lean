module

public import Gaussian.ShortRangeClassicalCutoffNash
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original counting scale of the localized cutoff Nash estimate. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The cutoff-size and leakage terms in the local Nash maximum fit
the same inverse elapsed time as its rigidity term, with the original
counting scale (1/N). -/
theorem shortRange_cutoff_nash_peak_from_scale
    {N time cutoff mesh error meshConstant errorConstant growth leakage value : ℝ}
    (hN : 0 < N) (hTime : 0 < time) (hTime₁ : time ≤ 1) (hCutoff : N * time ≤ cutoff)
    (hMesh₀ : 0 ≤ mesh) (hError₀ : 0 ≤ error) (hMeshC : 0 ≤ meshConstant) (hErrorC : 0 ≤ errorConstant)
    (hGrowth : 1 ≤ growth) (hMesh : mesh ≤ meshConstant / N) (hError : error ≤ errorConstant * growth / N)
    (hLeak : 8 * leakage ≤ (N⁻¹)^2)
    (hBound : value ≤ max (32 / cutoff) (max (Real.sqrt (8 * leakage))
      (80 * ((mesh + 2 * error)^2 / N⁻¹) / time))) :
    value ≤ (33 + 80 * (meshConstant + 2 * errorConstant)^2) * growth^2 / (N * time) := by
  let D := meshConstant + 2 * errorConstant
  let C := (33 + 80 * D^2) * growth^2
  have hW : 0 < N * time := mul_pos hN hTime
  have hG₀ : 0 ≤ growth := zero_le_one.trans hGrowth
  have hD : 0 ≤ D := by unfold D; positivity
  have hG₂ : 1 ≤ growth^2 := by
    have q := mul_le_mul hGrowth hGrowth zero_le_one hG₀
    rwa [one_mul,← pow_two] at q
  have hδ : mesh + 2 * error ≤ D * growth / N := by
    have hM := hMesh.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hMeshC hGrowth) hN.le)
    have q := add_le_add hM (mul_le_mul_of_nonneg_left hError (by norm_num : (0 : ℝ) ≤ 2))
    exact q.trans_eq (by unfold D; simp only [div_eq_mul_inv]; ring)
  have hCS : (mesh + 2 * error)^2 / N⁻¹ ≤ D^2 * growth^2 / N := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ mesh + 2 * error) (by positivity : 0 ≤ D * growth / N)).mpr hδ
    refine (div_le_div_of_nonneg_right h (inv_nonneg.mpr hN.le)).trans_eq ?_
    field_simp [hN.ne']
  have h32 : 32 ≤ C := by
    unfold C
    have q : (33 + 80 * D^2) * 1 ≤ (33 + 80 * D^2) * growth^2 :=
      mul_le_mul_of_nonneg_left hG₂ (by positivity)
    rw [mul_one] at q
    exact (show (32 : ℝ) ≤ 33 + 80 * D^2 by nlinarith only [sq_nonneg D]).trans q
  have h1 : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 32).trans h32
  have h80 : 80 * D^2 * growth^2 ≤ C := by
    unfold C
    nlinarith only [sq_nonneg growth]
  have hRoom : 32 / cutoff ≤ C / (N * time) :=
    (div_le_div_of_nonneg_left (by norm_num) hW hCutoff).trans (div_le_div_of_nonneg_right h32 hW.le)
  have hLeak' : Real.sqrt (8 * leakage) ≤ C / (N * time) := by
    have hSqrt := (Real.sqrt_le_sqrt hLeak).trans_eq (Real.sqrt_sq (inv_nonneg.mpr hN.le))
    refine hSqrt.trans ?_
    calc
      N⁻¹ = 1 / N := (one_div N).symm
      _ ≤ 1 / (N * time) := div_le_div_of_nonneg_left zero_le_one hW (mul_le_of_le_one_right hN.le hTime₁)
      _ ≤ _ := div_le_div_of_nonneg_right h1 hW.le
  have hT : 80 * ((mesh + 2 * error)^2 / N⁻¹) / time ≤ C / (N * time) := by
    calc
      _ ≤ 80 * (D^2 * growth^2 / N) / time := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCS (by norm_num)) hTime.le
      _ = (80 * D^2 * growth^2) / (N * time) := by simp only [div_eq_mul_inv,mul_inv]; ring
      _ ≤ _ := div_le_div_of_nonneg_right h80 hW.le
  exact hBound.trans (max_le hRoom (max_le hLeak' hT))

end LevyProbe
