module

public import Gaussian.ScalarEquation

/-! Comparison of Poisson lower bounds at two heights on one vertical line. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- On a fixed vertical line, increasing height can decrease the
imaginary trace by at most the inverse height ratio. -/
theorem mul_im_stieltjesVector_le_of_height_le {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (E : ℝ) {η h : ℝ} (hη : 0 < η) (hHeight : η ≤ h) :
    η*(stieltjesVector x ⟨E,η⟩).im ≤ h*(stieltjesVector x ⟨E,h⟩).im := by
  have hh := hη.trans_le hHeight
  rw [stieltjesVector_im,stieltjesVector_im]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
    zero_sub,← pow_two,neg_sq]
  rw [← mul_assoc,← mul_assoc h, mul_comm η, mul_comm h, mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [← mul_div_assoc,← pow_two]
  let a := (x i-E)^2
  have hη₂ : η^2 ≤ h^2 := pow_le_pow_left₀ hη.le hHeight 2
  change η^2/(a+η^2) ≤ h^2/(a+h^2)
  apply (div_le_div_iff₀ (by dsimp only [a]; positivity) (by dsimp only [a]; positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_right hη₂ (show 0 ≤ a from sq_nonneg _)]

/-- A lower bound at a fixed positive height gives a positive lower
bound uniformly through any larger bounded vertical window. -/
theorem im_stieltjesVector_ge_of_height_anchor {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (E : ℝ) {g h H c : ℝ} (hg : 0 < g)
    (hh : g ≤ h) (hH : h ≤ H) (hc : 0 ≤ c)
    (hLower : c ≤ (stieltjesVector x ⟨E,g⟩).im) :
    g*c/H ≤ (stieltjesVector x ⟨E,h⟩).im := by
  have hBound := (mul_le_mul_of_nonneg_left hLower hg.le).trans
    (mul_im_stieltjesVector_le_of_height_le x E hg hh)
  have hh₀ := hg.trans_le hh
  have hH₀ := hh₀.trans_le hH
  have hNonneg : 0 ≤ (stieltjesVector x ⟨E,h⟩).im := by
    apply nonneg_of_mul_nonneg_right ((mul_nonneg hg.le hc).trans hBound) hh₀
  apply (div_le_iff₀ hH₀).2
  exact hBound.trans (by
    rw [mul_comm h]
    exact mul_le_mul_of_nonneg_left hH hNonneg)

end LevyProbe
