module

public import Gaussian.ShortRangeAnnulusScale
public import Gaussian.ShortRangeTimeEnvelopes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale arithmetic for the optimized weighted homogenization error.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- `universalityperturbation2`: either the smoothed scale or the
starting peak gives the common reciprocal time factor in (3.118). -/
theorem min_inv_initial_smoothingTime_le {s₀ s₁ first time : ℝ}
    (h₀ : 0 < s₀) (h₁ : 0 < s₁) (hFirst : s₁ ≤ first) (hFirstHi : first ≤ 2 * s₁)
    (hTime : first ≤ time) :
    min s₁⁻¹ (time - first + s₀)⁻¹ ≤ 4 / (time + s₁) := by
  let u := time - first + s₀
  have hu : 0 < u := by dsimp [u]; linarith
  have hSum : 0 < time + s₁ := by linarith only [h₁, hFirst, hTime]
  have hMax : time + s₁ ≤ 4 * max s₁ u := by
    have h := le_max_left s₁ u
    have h' := le_max_right s₁ u
    dsimp [u] at h'
    linarith only [h, h', hFirstHi, h₀]
  have hBound : (max s₁ u)⁻¹ ≤ 4 / (time + s₁) := by
    have hp : 0 < max s₁ u := h₁.trans_le (le_max_left _ _)
    rw [← one_div]
    exact (div_le_div_iff₀ hp hSum).mpr (by simpa only [one_mul] using hMax)
  rcases le_total s₁ u with h | h
  · rw [max_eq_right h] at hBound
    exact (min_le_right s₁⁻¹ u⁻¹).trans hBound
  · rw [max_eq_left h] at hBound
    exact (min_le_left s₁⁻¹ u⁻¹).trans hBound

/-- The microscopic Itô correction fits inside the optimized annular
error as soon as the regularization scale exceeds the mesh. -/
theorem div_mesh_le_sqrt_width_div {mesh width smoothing : ℝ}
    (hMesh : mesh ≤ width) (hWidth : 0 ≤ width) (hSmoothing : 0 < smoothing)
    (hSmall : width ≤ smoothing) : mesh / smoothing ≤ Real.sqrt (width / smoothing) := by
  have hRatio : 0 ≤ width / smoothing := div_nonneg hWidth hSmoothing.le
  have hOne : width / smoothing ≤ 1 := (div_le_iff₀ hSmoothing).mpr (by simpa using hSmall)
  have hs := Real.sqrt_le_one.mpr hOne
  have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (width / smoothing))
  rw [← pow_two, Real.sq_sqrt hRatio, one_mul] at h
  exact (div_le_div_of_nonneg_right hMesh hSmoothing.le).trans h

/-- `universalityperturbation2`: balancing the annular and curvature
errors gives the square-root rate in (3.114), with the bounded
residual drift entering linearly. -/
theorem shortRange_optimizedComparison_scalar_le {mesh rigidity smoothing height force C : ℝ}
    (hMesh : 0 < mesh) (hRigid : 0 ≤ rigidity) (hSmooth : 0 < smoothing)
    (hSmall : 16 * (rigidity + mesh) ≤ smoothing) (hHeight : 0 ≤ height) (hC : 0 ≤ C) :
    ∃ k : ℕ, 0 < k ∧ 4 * rigidity ≤ (k : ℝ) * mesh ∧ (k : ℝ) * mesh ≤ smoothing / 2 ∧
      C * (((rigidity + mesh) / ((k : ℝ) * mesh)) * (height / smoothing) +
        ((k : ℝ) * mesh) * (height / smoothing^2) + mesh * (height / smoothing^2)) +
        force * (height / smoothing) ≤
        (4 * C * Real.sqrt ((rigidity + mesh) / smoothing) + force) * (height / smoothing) := by
  obtain ⟨k, hk, hRig, hUpper, hQuad, hCurv⟩ := exists_shortRangeAnnulusScale hMesh hRigid hSmooth hSmall
  refine ⟨k, hk, hRig, hUpper, ?_⟩
  let r := Real.sqrt ((rigidity + mesh) / smoothing)
  let H := height / smoothing
  have hH : 0 ≤ H := div_nonneg hHeight hSmooth.le
  have hMic := div_mesh_le_sqrt_width_div (by linarith only [hRigid] : mesh ≤ rigidity+mesh)
    (by positivity) hSmooth (by linarith only [hSmall, hMesh, hRigid])
  have hS := add_le_add (add_le_add (mul_le_mul_of_nonneg_right hQuad hH)
    (mul_le_mul_of_nonneg_right hCurv hH)) (mul_le_mul_of_nonneg_right hMic hH)
  have h := mul_le_mul_of_nonneg_left hS hC
  change _ ≤ (4 * C * r + force) * H
  simp only [r, H, div_eq_mul_inv, pow_two, mul_inv] at h ⊢
  nlinarith only [h]

/-- The physical Cauchy scale is a constant multiple of the shifted
smoothing time. This identity relates the optimized error to the
integrable time envelopes in (3.158). -/
theorem shortRangeComparisonEnvelope_rescale {time start smoothing width density force : ℝ}
    (hDensity : 0 < density) (hWidth : 0 ≤ width) (hSmooth : 0 < smoothing) :
    (Real.sqrt (width / (density * smoothing)) + force) / ((time + start) * density * smoothing) =
      ((Real.sqrt (width / density) / density) * smoothing^(-(3/2) : ℝ) +
        (force / density) * smoothing⁻¹) / (time + start) := by
  have hSqrt : Real.sqrt (width / (density * smoothing)) =
      Real.sqrt (width / density) * smoothing^(-(1/2) : ℝ) := by
    rw [div_mul_eq_div_div, Real.sqrt_div (div_nonneg hWidth hDensity.le), Real.sqrt_eq_rpow smoothing,
      Real.rpow_neg hSmooth.le, div_eq_mul_inv]
  have hPow : smoothing^(-(3/2) : ℝ) = smoothing^(-(1/2) : ℝ) * smoothing⁻¹ := by
    rw [show -(3/2 : ℝ) = -(1/2 : ℝ) + (-1) by norm_num, Real.rpow_add hSmooth]
    simp only [Real.rpow_neg hSmooth.le, Real.rpow_one]
  rw [hSqrt, hPow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end LevyProbe
