module

public import Limiting.AngularParameterDerivatives

/-! Directional derivative bounds with the angular singularity kept explicit. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

theorem norm_angularPairing_normalizedAngularDirection_le (z : ℂ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖angularPairing z (normalizedAngularDirection x)‖ ≤ ‖z‖ := by
  have h := angularPairing_norm_le (d := z) (u := normalizedAngularDirection x)
    (show 0 ≤ x from hx.1) (show 0 ≤ 1 - x from sub_nonneg.mpr hx.2)
  simpa [normalizedAngularDirection, show x + (1 - x) = 1 by ring] using h

theorem norm_angularValueParameterDerivative_le (p : ℝ) (z d : ℂ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖angularValueParameterDerivative p z x d‖ ≤
      |p| * ‖angularPairing z (normalizedAngularDirection x)‖ ^ (p - 1) * ‖d‖ := by
  unfold angularValueParameterDerivative
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_real]
  exact mul_le_mul_of_nonneg_left (norm_angularPairing_normalizedAngularDirection_le d hx)
    (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))

/-- The two terms of the mixed directional derivative, before singularity compensation. -/
theorem norm_angularWeightedParameterDerivative_le {p r : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (z d : ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    let A := angularPairing z (normalizedAngularDirection x)
    ‖angularWeightedParameterDerivative p r z x d‖ ≤
      2 * p * angularCenterWeight x ^ r * ‖d‖ *
        (‖A‖ ^ (p - 1) + (1 - p) * ‖z‖ * ‖A‖ ^ (p - 2)) := by
  let A := angularPairing z (normalizedAngularDirection x)
  let q := angularCenterWeight x
  let c (w : ℂ) := ((2 * p * w.im : ℝ) : ℂ) * Complex.I
  have hq : 0 ≤ q ^ r := Real.rpow_nonneg (abs_nonneg _) _
  have hC (w : ℂ) : ‖c w‖ ≤ 2 * p * ‖w‖ := by
    unfold c
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num), abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)
  have hP : ‖angularValueParameterDerivative (p - 1) z x d‖ ≤
      (1 - p) * ‖A‖ ^ (p - 2) * ‖d‖ := by
    have h := norm_angularValueParameterDerivative_le (p - 1) z d hx
    rw [abs_of_nonpos (sub_nonpos.mpr hp₁), neg_sub, show p - 1 - 1 = p - 2 by ring] at h
    exact h
  have hE₁ : ‖c d * A ^ ((p - 1 : ℝ) : ℂ)‖ ≤ 2 * p * ‖d‖ * ‖A‖ ^ (p - 1) := by
    rw [norm_mul, Complex.norm_cpow_real]
    exact mul_le_mul_of_nonneg_right (hC d) (Real.rpow_nonneg (norm_nonneg A) _)
  have hE₂ : ‖c z * angularValueParameterDerivative (p - 1) z x d‖ ≤
      (2 * p * ‖z‖) * ((1 - p) * ‖A‖ ^ (p - 2) * ‖d‖) := by
    rw [norm_mul]
    exact mul_le_mul (hC z) hP (norm_nonneg _) (by positivity)
  change ‖((q ^ r : ℝ) : ℂ) * (c d * A ^ ((p - 1 : ℝ) : ℂ) +
    c z * angularValueParameterDerivative (p - 1) z x d)‖ ≤ _
  rw [norm_mul, Complex.norm_of_nonneg hq]
  calc
    _ ≤ q ^ r * (2 * p * ‖d‖ * ‖A‖ ^ (p - 1) +
        (2 * p * ‖z‖) * ((1 - p) * ‖A‖ ^ (p - 2) * ‖d‖)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hE₁ hE₂)) hq
    _ = _ := by ring

/-- Away from the zero center weight, the coefficient derivative is bounded at the sharp
weighted power of the angular distance. -/
theorem norm_angularWeightedParameterDerivative_le_centerPower {p r : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) {z : ℂ} (hz : z ≠ 0) (d : ℂ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hq : 0 < angularCenterWeight x) :
    ‖angularWeightedParameterDerivative p r z x d‖ ≤
      4 * p * ‖d‖ * ‖z‖ ^ (p - 1) * angularCenterWeight x ^ (r + p - 2) := by
  let q := angularCenterWeight x
  let A := angularPairing z (normalizedAngularDirection x)
  let m := ‖z‖
  have hm : 0 < m := norm_pos_iff.mpr hz
  have hL : m * q ≤ ‖A‖ := norm_angularPairing_normalizedAngularDirection_ge z (angularCenterWeight_le_one hx)
  have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hm hq) hL (show p - 1 ≤ 0 by linarith)
  have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos hm hq) hL (show p - 2 ≤ 0 by linarith)
  have hW : 0 ≤ 2 * p * q ^ r * ‖d‖ := by positivity
  have hD0 := norm_angularWeightedParameterDerivative_le (r := r) hp.le hp₁.le z d hx
  dsimp only at hD0
  calc
    _ ≤ 2 * p * q ^ r * ‖d‖ * (‖A‖ ^ (p - 1) + (1 - p) * m * ‖A‖ ^ (p - 2)) := hD0
    _ ≤ 2 * p * q ^ r * ‖d‖ * ((m * q) ^ (p - 1) + (1 - p) * m * (m * q) ^ (p - 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))) hW
    _ = 2 * p * ‖d‖ * m ^ (p - 1) * (q ^ (r + p - 1) + (1 - p) * q ^ (r + p - 2)) := by
      rw [Real.mul_rpow hm.le hq.le, Real.mul_rpow hm.le hq.le]
      have hmStep : m * m ^ (p - 2) = m ^ (p - 1) := by
        calc
          _ = m ^ (1 : ℝ) * m ^ (p - 2) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hm]; congr 1; ring
      calc
        _ = 2 * p * ‖d‖ * (m ^ (p - 1) * (q ^ r * q ^ (p - 1)) +
              (1 - p) * (m * m ^ (p - 2)) * (q ^ r * q ^ (p - 2))) := by ring
        _ = _ := by rw [hmStep, ← Real.rpow_add hq, ← Real.rpow_add hq,
            show r + (p - 1) = r + p - 1 by ring, show r + (p - 2) = r + p - 2 by ring]; ring
    _ ≤ _ := by
      have hqLe : q ≤ 1 := angularCenterWeight_le_one hx
      have hqPow := Real.rpow_le_rpow_of_exponent_ge hq hqLe (show r + p - 2 ≤ r + p - 1 by linarith)
      have hqTerm := mul_le_of_le_one_left (Real.rpow_nonneg hq.le (r + p - 2))
        (show 1 - p ≤ 1 by linarith)
      have h := mul_le_mul_of_nonneg_left (add_le_add hqPow hqTerm)
        (show 0 ≤ 2 * p * ‖d‖ * m ^ (p - 1) by positivity)
      exact h.trans_eq (by ring)

end LevyProbe
