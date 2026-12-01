module

public import Gaussian.DeformedShiftVarianceContourFar
public import Gaussian.DeformedShiftNativeStability

/-! The raw raised poles in the contour estimates stay in the original
native bulk regularity region. -/

@[expose] public section
noncomputable section

open Set
open scoped ComplexConjugate

namespace LevyProbe

theorem stieltjesVector_raised_im_le_of_regularAt
    {n : ℕ} (u : UpperEntries n) {E₀ r η₀ A x k : ℝ}
    (hReg : RegularAt u E₀ r η₀ 1 A) (hx : x ∈ Icc (E₀-r) (E₀+r))
    (hk : 0 < k) (hk₀ : η₀ ≤ k) (hk₁ : k ≤ 1) :
    (stieltjesVector (eigenvalue u) ((x:ℂ)+(k:ℂ)*Complex.I)).im ≤ A := by
  rw [← traceResolvent_eq_stieltjesVector]
  exact (hReg.2.2 x k ⟨hx,hk,hk₀,hk₁⟩).2

theorem eventually_deformedShift_native_subordinate_corridor
    {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let H := 1/(16*A^2)
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
      0 < r → r ≤ 1 → (n:ℝ)^(δ-1) ≤ η₀ → (n:ℝ)^(2*δ)*η₀ < r →
      RegularAt u E₀ r η₀ 1 A → (n:ℝ)^δ*η₀ ≤ t → t ≤ (n:ℝ)^(-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      0 < t ∧ ∀ z : ℂ, z.re ∈ Icc (E₀-r/2) (E₀+r/2) → 0 < |z.im| → |z.im| ≤ H →
        let w := deformedShiftSubordinatePoint u t z
        w.re ∈ Icc (E₀-r) (E₀+r) ∧ (0 < w.im ↔ 0 < z.im) ∧
          |z.im|+t/A ≤ |w.im| ∧ |w.im| ≤ |z.im|+t*A := by
  intro H
  obtain ⟨_,_,nReg,hReg⟩ := deterministicGaussianLaw_with_characteristicInput δ (1/2) A
    hδ (by norm_num) (by norm_num) hA
  obtain ⟨nCorr,hCorr⟩ := eventually_diagonalCharacteristic_regular_corridor hδ hA
  refine ⟨max nReg nCorr,?_⟩
  intro n hn hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hRegular ht₀ ht₁ hu
  obtain ⟨ht,_,hCorr⟩ := hCorr n ((le_max_right _ _).trans hn) hn₀ u E₀ r η₀ t
    hr hr₁ hη₀ hScale hRegular ht₀ ht₁ hu
  have hReg := hReg n ((le_max_left _ _).trans hn) hn₀ u E₀ r η₀ t
    hr hr₁ hη₀ hScale hRegular ht₀ ht₁
  have hH : H ≤ 1/2 := by
    unfold H
    apply (div_le_iff₀ (by positivity : 0 < 16*A^2)).2
    nlinarith only [hA,sq_nonneg (A-1)]
  have hA₀ : 0 < A := zero_lt_one.trans hA
  refine ⟨ht,?_⟩
  have hUpper (z : ℂ) (hE : z.re ∈ Icc (E₀-r/2) (E₀+r/2)) (hz : 0 < z.im) (hHz : z.im ≤ H) :
      let w := deformedShiftSubordinatePoint u t z
      w.re ∈ Icc (E₀-r) (E₀+r) ∧ 0 < w.im ∧
        z.im+t/A ≤ w.im ∧ w.im ≤ z.im+t*A := by
    intro w
    have hw : w = subordinatePoint u t z.re z.im := by
      simp only [w,deformedShiftSubordinatePoint,subordinatePoint,
        deformedFreeStieltjesComplex_of_im_nonneg u t hz.le,Complex.re_add_im]
    have hWindow : InRectangle (Icc (E₀-(1-1/2)*r) (E₀+(1-1/2)*r)) 0 (1-(1/2)*r) z.re z.im := by
      refine ⟨?_,hz,hz.le,hHz.trans (hH.trans ?_)⟩
      · simpa only [show (1-1/2:ℝ)*r = r/2 by ring] using hE
      · linarith only [hr₁]
    have hRe : w.re ∈ Icc (E₀-r) (E₀+r) := by
      rw [hw]
      exact (hReg z.re z.im hWindow).1.1
    have hC := hCorr z.re z.im ⟨hE,hz,hz.le,hHz⟩
    have hIm : w.im = z.im+t*(freeStieltjes u t z.re z.im).im := by rw [hw,subordinatePoint_im]
    have hLower : z.im+t/A ≤ w.im := by
      rw [hIm,div_eq_mul_inv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hC.1) ht.le)
    have hHigher : w.im ≤ z.im+t*A := by
      rw [hIm]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hC.2.1 ht.le)
    exact ⟨hRe,(add_pos hz (div_pos ht hA₀)).trans_le hLower,hLower,hHigher⟩
  intro z hE hz hHz w
  rcases lt_or_gt_of_ne (abs_pos.mp hz) with hz | hz
  · have hZ : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using hz
    have hC := hUpper (conj z) (by simpa only [Complex.conj_re] using hE) hZ
      (by simpa only [Complex.conj_im,abs_of_neg hz] using hHz)
    rw [deformedShiftSubordinatePoint_conj u t hz.ne] at hC
    simp only [Complex.conj_re,Complex.conj_im] at hC
    have hNeg : (deformedShiftSubordinatePoint u t z).im < 0 := neg_pos.mp hC.2.1
    change _ ∧ (0 < (deformedShiftSubordinatePoint u t z).im ↔ _) ∧ _ ∧ _
    rw [abs_of_neg hz,abs_of_neg hNeg]
    exact ⟨hC.1,iff_of_false hNeg.not_gt hz.not_gt,hC.2.2⟩
  · have hC := hUpper z hE hz (by simpa only [abs_of_pos hz] using hHz)
    change _ ∧ (0 < (deformedShiftSubordinatePoint u t z).im ↔ _) ∧ _ ∧ _
    rw [abs_of_pos hz,abs_of_pos hC.2.1]
    exact ⟨hC.1,iff_of_true hC.2.1 hz,hC.2.2⟩

end LevyProbe
