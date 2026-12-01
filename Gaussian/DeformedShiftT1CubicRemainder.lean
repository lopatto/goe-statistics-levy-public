module

public import Gaussian.ShiftExpectationBounds
import Mathlib.Analysis.Complex.Basic

/-! The signed cubic term in the LSY diagonal expansion is retained
before applying absolute estimates to the fourth-order remainder. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- One additional exact inverse expansion isolates the signed cube. -/
theorem centered_schur_cubic_remainder_eq
    {A a : ℂ} (hA : A ≠ 0) (ha : a ≠ 0) :
    (A-a)^3/(a^3*A) = (A-a)^3/a^4-(A-a)^4/(a^4*A) := by
  field_simp [hA,ha]
  ring

/-- The cubic remainder keeps the signed expectation and charges the
fourth moment on the measured good and exceptional sets separately. -/
theorem norm_integral_centered_schur_cubic_remainder_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A W : Ω → ℂ} (hA : Measurable A) (hW : Measurable W)
    {a : ℂ} (ha : a ≠ 0)
    {L l M : ℝ} (hL : 0 < L) (hl : 0 < l) (hM : 0 ≤ M)
    (hWb : ∀ w, ‖W w‖ ≤ M) (hGlobal : ∀ w, l ≤ ‖A w‖)
    {G : Set Ω} (hG : MeasurableSet G) (hFloor : ∀ w ∈ G, L ≤ ‖A w‖)
    (hCubic : Integrable (fun w => W w*(A w-a)^3) μ)
    (hFourth : Integrable (fun w => ‖A w-a‖^4) μ) :
    ‖∫ w, W w*((A w-a)^3/(a^3*A w)) ∂μ‖ ≤
      (‖∫ w, W w*(A w-a)^3 ∂μ‖ +
        (M/L)*(∫ w in G, ‖A w-a‖^4 ∂μ) + (M/l)*(∫ w in Gᶜ, ‖A w-a‖^4 ∂μ))/‖a‖^4 := by
  let D (w : Ω) := A w-a
  let C (w : Ω) := W w*(D w)^3
  let Q (w : Ω) := W w*(D w)^4/A w
  have hQm : Measurable Q := (hW.mul ((hA.sub_const a).pow_const 4)).div hA
  have hPoint (w : Ω) {p : ℝ} (hp : 0 < p) (hF : p ≤ ‖A w‖) :
      ‖Q w‖ ≤ (M/p)*‖D w‖^4 := by
    change ‖W w*(D w)^4/A w‖ ≤ (M/p)*‖D w‖^4
    rw [norm_div,norm_mul,norm_pow]
    calc
      _ ≤ (M*‖D w‖^4)/p := (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hWb w) (by positivity)) (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) hp hF)
      _ = _ := by ring
  have hQi : Integrable Q μ := (hFourth.const_mul (M/l)).mono' hQm.aestronglyMeasurable
    (ae_of_all _ fun w => hPoint w hl (hGlobal w))
  have hSplit (w : Ω) : W w*((A w-a)^3/(a^3*A w)) = C w/a^4-Q w/a^4 := by
    rw [centered_schur_cubic_remainder_eq (norm_pos_iff.mp (hl.trans_le (hGlobal w))) ha]
    unfold C Q D
    ring
  simp_rw [hSplit,div_eq_mul_inv]
  rw [integral_sub (hCubic.mul_const _) (hQi.mul_const _),integral_mul_const,integral_mul_const,← sub_mul,norm_mul,
    norm_inv,norm_pow]
  have hQG : ‖∫ w in G, Q w ∂μ‖ ≤ (M/L)*(∫ w in G, ‖D w‖^4 ∂μ) := by
    refine (norm_integral_le_of_norm_le (hFourth.integrableOn.const_mul (M/L))
      (by filter_upwards [ae_restrict_mem hG] with w hw; exact hPoint w hL (hFloor w hw))).trans_eq ?_
    rw [integral_const_mul]
  have hQbad : ‖∫ w in Gᶜ, Q w ∂μ‖ ≤ (M/l)*(∫ w in Gᶜ, ‖D w‖^4 ∂μ) := by
    refine (norm_integral_le_of_norm_le (hFourth.integrableOn.const_mul (M/l))
      (ae_of_all _ fun w => hPoint w hl (hGlobal w))).trans_eq ?_
    rw [integral_const_mul]
  have hQall : ‖∫ w, Q w ∂μ‖ ≤ (M/L)*(∫ w in G, ‖D w‖^4 ∂μ)+(M/l)*(∫ w in Gᶜ, ‖D w‖^4 ∂μ) := by
    rw [← integral_add_compl hG hQi]
    exact (norm_add_le _ _).trans (add_le_add hQG hQbad)
  refine (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add le_rfl hQall))
    (inv_nonneg.mpr (by positivity))).trans_eq ?_
  change _ = (‖∫ w, C w ∂μ‖+(M/L)*(∫ w in G, ‖D w‖^4 ∂μ)+(M/l)*(∫ w in Gᶜ, ‖D w‖^4 ∂μ))/‖a‖^4
  ring

end LevyProbe
