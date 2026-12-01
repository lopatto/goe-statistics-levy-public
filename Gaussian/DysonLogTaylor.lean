module

public import Gaussian.DysonLogObservable

/-! Uniform second-order expansion of the logarithmic gap observable. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- At every nonzero real gap, a perturbation smaller than half the gap has a cubic log remainder. -/
theorem abs_log_gap_sub_second_order_le {a h : ℝ}
    (ha : a ≠ 0) (hsmall : |h| ≤ |a| / 2) :
    |Real.log (a + h) - Real.log a - h / a + (h / a)^2 / 2| ≤ 2 * |h / a|^3 := by
  let z : ℝ := h / a
  have hAbs : |z| ≤ 1 / 2 := by
    rw [show |z| = |h| / |a| from abs_div _ _]
    apply (div_le_iff₀ (abs_pos.mpr ha)).2
    linarith
  have hOne : 1 + z ≠ 0 := by
    have hLeft := neg_abs_le z
    linarith
  have hMul : a + h = a * (1 + z) := by
    dsimp [z]
    field_simp
  have hLog := Real.log_mul ha hOne
  rw [← hMul] at hLog
  have hTaylor := Real.abs_log_sub_add_sum_range_le
    (x := -z) (by rw [abs_neg]; linarith : |-z| < 1) 2
  norm_num [Finset.sum_range_succ, abs_neg] at hTaylor
  change |Real.log (a + h) - Real.log a - z + z^2 / 2| ≤ 2 * |z|^3
  rw [hLog]
  calc
    _ ≤ |z|^3 / (1 - |z|) := by
      convert hTaylor using 2 <;> ring_nf
    _ ≤ |z|^3 / (1 / 2) := div_le_div_of_nonneg_left
      (pow_nonneg (abs_nonneg z) _) (by norm_num) (by linarith)
    _ = _ := by ring

/-- A uniform expansion of the log-Vandermonde away from collisions. The quadratic term uses
ordered pairs, so the coefficient is one fourth. -/
theorem abs_dysonLogVandermonde_sub_second_order_le {n : ℕ} {d h : Fin n → ℝ} {g : ℝ}
    (hg : 0 < g) (hGap : ∀ i j, i ≠ j → g ≤ |d i - d j|)
    (hSmall : ‖h‖ ≤ g / 4) :
    |dysonLogVandermonde (d + h) - dysonLogVandermonde d -
        (2 : ℝ)⁻¹ * (∑ i, ∑ j, (h i - h j) / (d i - d j)) +
        (4 : ℝ)⁻¹ * (∑ i, ∑ j, ((h i - h j) / (d i - d j))^2)| ≤
      (n : ℝ)^2 * (2 / g)^3 * ‖h‖^3 := by
  let R (i j : Fin n) := Real.log (d i - d j + (h i - h j)) -
    Real.log (d i - d j) - (h i - h j) / (d i - d j) +
      ((h i - h j) / (d i - d j))^2 / 2
  have hTerm (i j : Fin n) : |R i j| ≤ 2 * (2 * ‖h‖ / g)^3 := by
    by_cases hij : i = j
    · subst j
      simp [R] <;> positivity
    have hi : |h i| ≤ ‖h‖ := norm_le_pi_norm h i
    have hj : |h j| ≤ ‖h‖ := norm_le_pi_norm h j
    have hDiff : |h i - h j| ≤ 2 * ‖h‖ :=
      (abs_sub_le (h i) 0 (h j)).trans (by simp only [sub_zero, zero_sub, abs_neg]; linarith)
    have hGap' := hGap i j hij
    have hPos : 0 < |d i - d j| := hg.trans_le hGap'
    have hHalf : |h i - h j| ≤ |d i - d j| / 2 := by linarith
    have hRatio : |(h i - h j) / (d i - d j)| ≤ 2 * ‖h‖ / g := by
      rw [abs_div]
      exact (div_le_div_of_nonneg_right hDiff hPos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hg hGap')
    exact (abs_log_gap_sub_second_order_le (abs_pos.mp hPos) hHalf).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hRatio _) (by norm_num))
  have hSum :
      dysonLogVandermonde (d + h) - dysonLogVandermonde d -
        (2 : ℝ)⁻¹ * (∑ i, ∑ j, (h i - h j) / (d i - d j)) +
        (4 : ℝ)⁻¹ * (∑ i, ∑ j, ((h i - h j) / (d i - d j))^2) =
      (2 : ℝ)⁻¹ * ∑ i, ∑ j, R i j := by
    unfold R dysonLogVandermonde
    simp only [Pi.add_apply]
    have hReorder (i j : Fin n) :
        d i + h i - (d j + h j) = d i - d j + (h i - h j) := by ring
    simp_rw [hReorder, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  rw [hSum, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]
  calc
    _ ≤ (2 : ℝ)⁻¹ * ∑ i, ∑ j, |R i j| := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (2 : ℝ)⁻¹ * ∑ _i : Fin n, ∑ _j : Fin n, 2 * (2 * ‖h‖ / g)^3 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hTerm i j) (by norm_num)
    _ = _ := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

end LevyProbe
