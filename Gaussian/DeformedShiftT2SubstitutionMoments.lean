module

public import Gaussian.DeformedShiftT2DeletionError
public import Gaussian.ShiftT2ProductMoments
import Gaussian.GOEConditioning

/-! Moment scales for the actual native Schur variables give the compact
bound used in the inner spectral integration of T2. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- For a measured good Schur denominator, the two actual linearly
subtracted deletion terms cost one mixed fourth moment or a reciprocal
quadratic moment. The exceptional denominator is absorbed in the same scale. -/
theorem norm_deformedShiftComplexDeletionCovariance_sub_T2_linear_le_of_moments
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {W : UpperEntries n → ℂ} (hW : MemLp W 2 (gaussianFrom u t))
    {S : Set (UpperEntries n)} (hS : MeasurableSet S) {L : ℝ} (hL : 0 < L)
    (hFloor : ∀ w ∈ S, L ≤ ‖deformedShiftSchurDenominator w i z.re z.im‖)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
    let a₀ := ∫ w, A w ∂μ
    let b := ∫ w, B w ∂μ
    let X (w : UpperEntries n) := A w-a₀
    let Y (w : UpperEntries n) := B w-b
    let M := 2*(‖1+b‖+β)
    μ.real Sᶜ ≤ (a/L)^4 → a₀ ≠ 0 →
    (∫ w, ‖X w‖^4 ∂μ) ≤ α^4 → (∫ w, ‖X w‖^8 ∂μ) ≤ α^8 →
    (∫ w, ‖X w‖^16 ∂μ) ≤ α^16 →
    (∫ w, ‖Y w‖^4 ∂μ) ≤ β^4 → (∫ w, ‖Y w‖^8 ∂μ) ≤ β^8 →
    ‖deformedShiftComplexDeletionCovariance μ i W z-
      (-(∫ w, W w*Y w ∂μ)/a₀+(1+b)/(a₀^2)*(∫ w, W w*X w ∂μ))‖ ≤
      Real.sqrt (∫ w, ‖W w‖^2 ∂μ)/‖a₀‖^2*(α*β+2*α^2*M/L) := by
  intro μ a A B a₀ b X Y M hp ha₀ hX₄ hX₈ hX₁₆ hY₄ hY₈
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let V (w : UpperEntries n) := 1+B w
  have ha : 0 < a := abs_pos.mpr hz
  have hM : 0 ≤ M := by unfold M; positivity
  have hX {k : ℕ} (hk : 0 < k) : MemLp X k μ :=
    (memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz hk).sub (memLp_const a₀)
  have hB {k : ℕ} (hk : 0 < k) : MemLp B k μ :=
    memLp_deformedShiftSchurTraceResponse_nat_of_ne u hu i ht hz hk
  have hY {k : ℕ} (hk : 0 < k) : MemLp Y k μ := (hB hk).sub (memLp_const b)
  have hV {k : ℕ} (hk : 0 < k) : MemLp V k μ := (memLp_const (1:ℂ)).add (hB hk)
  have hVM {k : ℕ} (hk : 0 < k) (hβ' : (∫ w, ‖Y w‖^k ∂μ) ≤ β^k) :
      (∫ w, ‖V w‖^k ∂μ) ≤ M^k := by
    have he (w : UpperEntries n) : V w = (1+b)+Y w := by unfold V Y; ring
    simp_rw [he]
    exact integral_norm_pow_add_const_le_of_centered_moment (hY hk) (1+b) hβ hβ'
  have hk₄ : 0 < (4:ℕ) := by decide
  have hk₈ : 0 < (8:ℕ) := by decide
  have hk₁₆ : 0 < (16:ℕ) := by decide
  obtain ⟨hU,hF₂,hF₄⟩ := integral_norm_pow_schurDeletionProducts_le
    (hX hk₄) (hX hk₈) (hX hk₁₆) (hY hk₄) (hV hk₄) (hV hk₈) hα hβ hM
    hX₄ hX₈ hX₁₆ hY₄ (hVM hk₄ hY₄) (hVM hk₈ hY₈)
  have hU' := (Real.sqrt_le_sqrt hU).trans_eq (Real.sqrt_sq (mul_nonneg hα hβ))
  let P := α^2*M
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg _) hM
  have hF₄' : Real.sqrt (∫ w, ‖X w^2*V w‖^4 ∂μ) ≤ P^2 :=
    (Real.sqrt_le_sqrt hF₄).trans_eq (by rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,Real.sqrt_sq (sq_nonneg _)])
  have hp' : Real.sqrt (μ.real Sᶜ) ≤ (a/L)^2 :=
    (Real.sqrt_le_sqrt hp).trans_eq (by rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,Real.sqrt_sq (sq_nonneg _)])
  have hSum : P^2/L^2+P^2*(a/L)^2/a^2 ≤ (2*P/L)^2 := by
    field_simp [hL.ne',ha.ne']
    nlinarith only [sq_nonneg (P*a)]
  have hV' : Real.sqrt ((∫ w, ‖X w^2*V w‖^2 ∂μ)/L^2+
      Real.sqrt (∫ w, ‖X w^2*V w‖^4 ∂μ)*Real.sqrt (μ.real Sᶜ)/a^2) ≤ 2*P/L := by
    refine (Real.sqrt_le_sqrt ((add_le_add (div_le_div_of_nonneg_right hF₂ (sq_nonneg _))
      (div_le_div_of_nonneg_right (mul_le_mul hF₄' hp' (Real.sqrt_nonneg _) (sq_nonneg _))
        (sq_nonneg _))).trans hSum)).trans_eq (Real.sqrt_sq (by positivity))
  have h := norm_deformedShiftComplexDeletionCovariance_sub_T2_linear_le u hu i ht hz hW hS hL hFloor ha₀
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hU' (hV'.trans_eq (by unfold P; ring))) (by positivity))

end LevyProbe
