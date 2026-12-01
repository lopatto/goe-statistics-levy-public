module

public import Gaussian.DeformedShiftT2LinearError
public import Gaussian.DeformedShiftT2PhaseSiteRate
public import Gaussian.DeformedShiftT2DeletionKernel
public import Gaussian.DeformedShiftHolomorphicLoop
import Gaussian.GOEConditioning

/-! The actual phase replacement inserts the full inner deletion
Helffer–Sjöstrand integral with its signed characteristic coefficient. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- One full inner deletion integral before its outer Schur coefficient. -/
def deformedShiftT2FullInner {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f χ : ℝ → ℝ) (i : Fin n) (s : ℝ) (z : ℂ) : ℂ :=
  ∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2*
    deformedShiftComplexDeletionCovariance (gaussianFrom u t) i
      (deformedShiftT2OuterWeight u t f i s z) ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I)

/-- The solved T2 term after the first-order replacement of the
actual full/minor characteristic phase difference. -/
def deformedShiftT2SolvedFullArea {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f χ : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℂ :=
  ((s : ℂ)*Complex.I/(Complex.ofReal (2*Real.pi)))*
  ((∑ i, deformedShiftT2FullInner u t f χ i s z/(deformedShiftMeanSchurDenominator u i t z)^2)/
    (1-deformedShiftExpectedSchurResponse u t z))

/-- The measured source moments control the actual phase Taylor and
diagonal reciprocal replacement at one site. -/
theorem norm_deformedShiftT2_phase_sub_fullInner_site_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) (s : ℝ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) {e : ℝ} (he : 0 < e)
    (hχ₁ : ∀ y ∈ Ioo (-e) e, χ y = 1) (heven : ∀ y, χ (-y) = χ y)
    {S : Set (UpperEntries n)} (hS : MeasurableSet S)
    {d L α V : ℝ} (hd : 0 ≤ d) (hL : 0 < L) (hα : 0 ≤ α)
    (hdL : d ≤ L/2)
    (hFloor : ∀ w ∈ S, L/2 ≤ ‖deformedShiftSchurDenominator w i z.re z.im‖) :
    let μ := gaussianFrom u t
    let a := z.im
    let A := deformedShiftMeanSchurDenominator u i t z
    let X (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im-A
    let p := μ.real Sᶜ
    let W := shiftSpectralPhase μ f s
    let P := deformedShiftMinorPhase μ f i s
    let G (w : UpperEntries n) := diagonalResolvent w i z.re z.im-
      (∫ v, diagonalResolvent v i z.re z.im ∂μ)
    L ≤ ‖A‖ → p ≤ (a/L)^4 → (∀ w ∈ S, ‖X w‖ ≤ d) →
    (∫ w, (deformedShiftDeletionStatistic μ f i w)^2 ∂μ) ≤ V →
    (∫ w, ‖X w‖^4 ∂μ) ≤ α^4 → (∫ w, ‖X w‖^8 ∂μ) ≤ α^8 →
    ‖(∫ w, G w*(W w-P w) ∂μ)-
      ((s : ℂ)*Complex.I/(Complex.ofReal (2*Real.pi)))*
        (deformedShiftT2FullInner u t f χ i s z/A^2)‖ ≤
      (4*s^2*d*V+6*|s| *Real.sqrt V*α^2/L)/‖A‖^2+
        s^2*(2/a)*p*(V+(4*(n : ℝ)*B)^2) := by
  intro μ a A X p W P G hA hp hGood hPhase hFour hEight
  have hA₀ : 0 < ‖A‖ := hL.trans_le hA
  have hAa : a ≤ ‖A‖ := by
    simpa only [A,abs_of_pos hz] using abs_im_le_norm_deformedShiftMeanSchurDenominator u i t hz.ne'
  have h := norm_integral_phaseDifference_sub_helffer_centeredSchur_le u hu i ht hz s
    hf hχ hfS hχS hB he hχ₁ heven hS hd (half_pos hL) hFloor
  dsimp only at h
  specialize h hAa (hdL.trans (div_le_div_of_nonneg_right hA (by norm_num))) hGood
  have hScale := deformedShift_T2_phaseSite_error_le (s := s) (B := 4*(n : ℝ)*B) hz hL hA₀ hd hα
    (show 0 ≤ p from measureReal_nonneg) hPhase hFour hEight hp
  have heq : ((s : ℂ)*Complex.I/(Complex.ofReal (2*Real.pi)))*
      (deformedShiftT2FullInner u t f χ i s z/A^2) =
      ((s : ℂ)*Complex.I/A^2)*(Complex.ofReal (2*Real.pi))⁻¹*
        deformedShiftT2FullInner u t f χ i s z := by
    simp only [div_eq_mul_inv]
    ring
  rw [heq]
  exact h.trans hScale

/-- The complete T2 phase error sums against the actual outer
inverse-square Ward average before solving the scalar loop. -/
theorem norm_deformedShiftT2_solved_phase_sub_fullArea_le_of_site_bounds
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) (t : ℝ)
    (f χ : ℝ → ℝ) (s : ℝ) (z : ℂ) {L b M C D : ℝ}
    (hL : 0 < L) (hb : 0 < b) (hC : 0 ≤ C)
    (hStab : b ≤ ‖1-deformedShiftExpectedSchurResponse u t z‖)
    (hWard : (∑ i : Fin n, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2)/(n : ℝ) ≤ M/L) :
    let μ := gaussianFrom u t
    let v (i : Fin n) := deformedShiftMeanSchurDenominator u i t z
    let W := shiftSpectralPhase μ f s
    let P (i : Fin n) := deformedShiftMinorPhase μ f i s
    let G (i : Fin n) (w : UpperEntries n) := diagonalResolvent w i z.re z.im-
      (∫ y, diagonalResolvent y i z.re z.im ∂μ)
    let A := (s : ℂ)*Complex.I/(Complex.ofReal (2*Real.pi))
    (∀ i : Fin n, ‖(∫ w, G i w*(W w-P i w) ∂μ)-
      A*(deformedShiftT2FullInner u t f χ i s z/(v i)^2)‖ ≤ C/‖v i‖^2+D) →
    ‖deformedShiftT2PhaseCovarianceComplex μ f s z/(1-deformedShiftExpectedSchurResponse u t z)-
      deformedShiftT2SolvedFullArea u t f χ s z‖ ≤
      (((n : ℝ)*M/L)*C+(n : ℝ)*D)/b := by
  intro μ v W P G A hs
  let T (i : Fin n) := (∫ w, G i w*(W w-P i w) ∂μ)-
    A*(deformedShiftT2FullInner u t f χ i s z/(v i)^2)
  let U := 1-deformedShiftExpectedSchurResponse u t z
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS := deformedShiftT2PhaseCovarianceComplex_eq_height μ f s z.re z.im
  rw [Complex.re_add_im] at hS
  change _ = ∑ i, ∫ w, G i w*(W w-P i w) ∂μ at hS
  have hEq : deformedShiftT2PhaseCovarianceComplex μ f s z/U-
      deformedShiftT2SolvedFullArea u t f χ s z = (∑ i, T i)/U := by
    rw [hS]
    unfold deformedShiftT2SolvedFullArea T
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    change (∑ i, ∫ w, G i w*(W w-P i w) ∂μ)/U-
      A*((∑ i, deformedShiftT2FullInner u t f χ i s z/(v i)^2)/U) = _
    simp only [div_eq_mul_inv]
    ring
  have hW : (∑ i, ‖(v i)⁻¹‖^2) ≤ (n : ℝ)*M/L :=
    ((div_le_iff₀ hN).1 hWard).trans_eq (by ring)
  have hBound : ‖∑ i, T i‖ ≤ ((n : ℝ)*M/L)*C+(n : ℝ)*D := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hs i))).trans ?_
    simp_rw [div_eq_mul_inv C,← inv_pow,← norm_inv]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left hW hC).trans_eq (mul_comm _ _)) le_rfl
  have hNonneg : 0 ≤ ((n : ℝ)*M/L)*C+(n : ℝ)*D := (norm_nonneg _).trans hBound
  rw [hEq,norm_div]
  exact (div_le_div_of_nonneg_right hBound (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left hNonneg hb hStab)

end LevyProbe
