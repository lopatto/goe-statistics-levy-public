module

public import Limiting.AngularArcCoordinates
public import Limiting.AngularCoefficientHolder
public import Limiting.AngularCoordinateHolder
import Local.PowerRegularity

/-! The quantitative regularity of the principal-power profiles in the weighted space. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

private theorem norm_angularPowerProfile_sub_coefficient_le {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {x y : ℂ} (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ‖angularPowerProfile p x a - angularPowerProfile p y a‖ ≤ 4 * ‖x - y‖ ^ p := by
  let u := normalizedAngularDirection a
  have hX : 0 ≤ (angularPairing x u).re := by simpa [u, re_angularPairing_normalizedAngularDirection] using hx
  have hY : 0 ≤ (angularPairing y u).re := by simpa [u, re_angularPairing_normalizedAngularDirection] using hy
  have h := norm_cpow_real_sub_le_on_right hp hp₁ hX hY
  have hEq : angularPairing x u - angularPairing y u = angularPairing (x - y) u := by
    simp only [← angularPairingCLM_apply, map_sub]
  change ‖angularPairing x u ^ (p : ℂ) - angularPairing y u ^ (p : ℂ)‖ ≤ _
  rw [hEq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
    (norm_angularPairing_normalizedAngularDirection_le (x - y) ha) hp.le) (by norm_num))

/-- The two weighted components together satisfy the forward Hölder estimate of normnear. -/
theorem norm_angularWeightedProfilePair_sub_le {p s : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hs : 0 < s) (hsP : s < p) (x y : AngularHalfPlane) :
    ‖angularWeightedProfilePair hp hp₁ (r := 1 - p + s) (by linarith) (by linarith) x -
      angularWeightedProfilePair hp hp₁ (r := 1 - p + s) (by linarith) (by linarith) y‖ ≤
      4 * ‖(x : ℂ) - (y : ℂ)‖ ^ p +
        8 * p * max ‖(x : ℂ)‖ ‖(y : ℂ)‖ ^ (p - s) * ‖(x : ℂ) - (y : ℂ)‖ ^ s := by
  let X := angularWeightedProfilePair hp hp₁ (r := 1 - p + s) (by linarith) (by linarith) x
  let Y := angularWeightedProfilePair hp hp₁ (r := 1 - p + s) (by linarith) (by linarith) y
  let A := 4 * ‖(x : ℂ) - (y : ℂ)‖ ^ p
  let B := 8 * p * max ‖(x : ℂ)‖ ‖(y : ℂ)‖ ^ (p - s) * ‖(x : ℂ) - (y : ℂ)‖ ^ s
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  change max ‖X.1 - Y.1‖ ‖X.2 - Y.2‖ ≤ A + B
  apply max_le
  · apply le_trans ((ContinuousMap.norm_le (X.1 - Y.1) hA).2 ?_) (le_add_of_nonneg_right hB)
    intro a
    exact norm_angularPowerProfile_sub_coefficient_le hp hp₁ x.property y.property a.property
  · apply le_trans ((ContinuousMap.norm_le (X.2 - Y.2) hB).2 ?_) (le_add_of_nonneg_left hA)
    intro a
    exact norm_angularWeightedPowerDerivative_sub_le hp hp₁ hs hsP x.property y.property a.property

/-- The version with parameter `a`, with an explicit constant uniform in `s`. -/
theorem norm_angularWeightedProfilePair_sub_le_amplitude {p s a : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hs : 0 < s) (hsP : s < p) (ha : a ∈ Ioo (0 : ℝ) 1) {x y : AngularHalfPlane}
    (hx : ‖(x : ℂ)‖ ≤ a⁻¹) (hy : ‖(y : ℂ)‖ ≤ a⁻¹) :
    ‖angularWeightedProfilePair hp hp₁ (r := 1 - p + s) (by linarith) (by linarith) x -
      angularWeightedProfilePair hp hp₁ (r := 1 - p + s) (by linarith) (by linarith) y‖ ≤
      8 * a ^ (-p) * (‖(x : ℂ) - (y : ℂ)‖ ^ p + a ^ s * ‖(x : ℂ) - (y : ℂ)‖ ^ s) := by
  let d := ‖(x : ℂ) - (y : ℂ)‖
  let M := max ‖(x : ℂ)‖ ‖(y : ℂ)‖
  have hM : M ≤ a⁻¹ := max_le hx hy
  have hMd := Real.rpow_le_rpow (show 0 ≤ M from (norm_nonneg _).trans (le_max_left _ _)) hM
    (show 0 ≤ p - s by linarith)
  rw [Real.inv_rpow ha.1.le, ← Real.rpow_neg ha.1.le, neg_sub] at hMd
  have hMpow : M ^ (p - s) ≤ a ^ (-p) * a ^ s := by
    rw [← Real.rpow_add ha.1, show -p + s = s - p by ring]
    exact hMd
  have haP : 1 ≤ a ^ (-p) := by
    have h := Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2.le (show -p ≤ 0 by linarith)
    simpa only [Real.rpow_zero] using h
  refine (norm_angularWeightedProfilePair_sub_le hp hp₁ hs hsP x y).trans ?_
  change 4 * d ^ p + 8 * p * M ^ (p - s) * d ^ s ≤ 8 * a ^ (-p) * (d ^ p + a ^ s * d ^ s)
  calc
    _ ≤ (8 * a ^ (-p)) * d ^ p + (8 * a ^ (-p) * a ^ s) * d ^ s := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
      · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
        have h := mul_le_mul (show 8 * p ≤ 8 by linarith) hMpow
          (Real.rpow_nonneg (show 0 ≤ M from (norm_nonneg _).trans (le_max_left _ _)) _) (by norm_num)
        exact h.trans_eq (by ring)
    _ = _ := by ring

/-- The value component is uniformly (s)-Hölder in the angle for (s≤p). -/
theorem norm_angularPowerProfile_sub_angle_le {p s : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hs : 0 < s) (hsP : s ≤ p) {z : ℂ} (hz : 0 ≤ z.re)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖angularPowerProfile p z x - angularPowerProfile p z y‖ ≤
      8 * ‖z‖ ^ p * |x - y| ^ s := by
  let X := angularPairing z (normalizedAngularDirection x)
  let Y := angularPairing z (normalizedAngularDirection y)
  have hX : 0 ≤ X.re := by simpa only [X, re_angularPairing_normalizedAngularDirection] using hz
  have hY : 0 ≤ Y.re := by simpa only [Y, re_angularPairing_normalizedAngularDirection] using hz
  have h := norm_cpow_real_sub_le_on_right hp hp₁ hX hY
  have heq : X - Y = Complex.I * ((2 * z.im * (x - y) : ℝ) : ℂ) := by
    simp only [X, Y, angularPairing_normalizedAngularDirection]
    push_cast
    ring
  have hPair : ‖X - Y‖ ≤ 2 * ‖z‖ * |x - y| := by
    rw [heq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num))
      (abs_nonneg _)
  have hA : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hPow := Real.rpow_le_rpow (norm_nonneg _) hPair hp.le
  have hSubPow := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x - y)) hA hs.le hsP
  have h₂ : (2 : ℝ) ^ p ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp₁.le
      _ = _ := Real.rpow_one _
  change ‖X ^ (p : ℂ) - Y ^ (p : ℂ)‖ ≤ _
  calc
    _ ≤ 4 * ‖X - Y‖ ^ p := h
    _ ≤ 4 * (2 * ‖z‖ * |x - y|) ^ p := mul_le_mul_of_nonneg_left hPow (by norm_num)
    _ = 4 * ((2 : ℝ) ^ p * ‖z‖ ^ p * |x - y| ^ p) := by
      rw [Real.mul_rpow (by positivity) (abs_nonneg _), Real.mul_rpow (by norm_num) (norm_nonneg _)]
    _ ≤ _ := by
      have h := mul_le_mul (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg (norm_nonneg z) p))
        hSubPow (Real.rpow_nonneg (abs_nonneg (x - y)) _)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg z) p))
      exact (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (4 : ℝ))).trans_eq (by ring)

end LevyProbe
