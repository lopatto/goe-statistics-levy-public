module

public import Gaussian.GOEFourierBandComparison
public import Gaussian.ShiftFourierCutoff
public import Gaussian.ShiftFourierLocalization

/-! Insert the quantitative GOE translation comparison and characteristic
function replacement into the localized inverse multiplier of LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology

namespace LevyProbe

private theorem integrable_shiftFourierEval_add {μ : Measure ℝ} [IsFiniteMeasure μ]
    {q : ℝ → ℂ} (hq : Integrable q) (s : ℝ) : Integrable (fun y => shiftFourierEval q (s + y)) μ := by
  apply (integrable_const (∫ ξ, ‖q ξ‖)).mono'
  · exact ((continuous_shiftFourierEval hq).comp (continuous_const.add continuous_id)).measurable.aestronglyMeasurable
  · exact ae_of_all _ fun _ => norm_shiftFourierEval_le q _

/-- A two-sample comparison with a nearly constant band supplies the local
Gaussian-averaging bound required by the inverse Fourier multiplier. -/
theorem norm_shiftFourierEval_sub_translate_le_of_comparison
    {q κ : ℝ → ℂ} (hq : Integrable q) (hκ : HasCompactSupport κ) (hκSmooth : ContDiff ℝ ∞ κ)
    (hCut : ∀ᵐ ξ ∂volume, q ξ = 0 ∨ κ ξ = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) (b s h : ℝ) {R W eG eCouple eChar : ℝ}
    (hR : 0 < R) (hW : |s - b| + R + |h| ≤ W) (m : ℕ) (G : ℝ → ℂ)
    (hTranslation : ∀ t h' : ℝ, |t| ≤ W → |h'| ≤ W → ‖G (t + h') - G t‖ ≤ eG)
    (hCompare : ∀ t : ℝ, |t| ≤ W → ‖(∫ y, shiftFourierEval q (t + y) ∂μ) - G t‖ ≤ eCouple)
    (hChar : ∀ᵐ ξ ∂volume, q ξ = 0 ∨
      ‖charFun μ (2 * Real.pi * ξ) - charFun (gaussianReal b v) (2 * Real.pi * ξ)‖ ≤ eChar) :
    ‖shiftFourierEval q (s + h) - shiftFourierEval q s‖ ≤
      (eG + 2 * eCouple + 2 * eChar * ∫ ξ, ‖q ξ‖) * (∫ y, ‖shiftInverseHeatKernel v κ y‖) +
        (2 * ∫ ξ, ‖q ξ‖) / R ^ m * ∫ y, |y| ^ m * ‖shiftInverseHeatKernel v κ y‖ := by
  let ν := gaussianReal b v
  let A (t : ℝ) := ∫ y, shiftFourierEval q (t + y) ∂μ
  let B (t : ℝ) := ∫ y, shiftFourierEval q (t + y) ∂ν
  let M := ∫ ξ, ‖q ξ‖
  let ε := eG + 2 * eCouple + 2 * eChar * M
  have hB (t : ℝ) (ht : |t| ≤ W) : ‖B t - G t‖ ≤ eChar * M + eCouple := by
    have hCharBound : ‖A t - B t‖ ≤ eChar * M :=
      norm_shiftFourierEval_integral_shift_sub_le_of_charFun hq μ ν hChar t
    rw [show B t - G t = (B t - A t) + (A t - G t) by ring]
    exact (norm_add_le _ _).trans (add_le_add
      (by rwa [norm_sub_rev]) (hCompare t ht))
  have hLocal (t : ℝ) (ht : |t - (s - b)| ≤ R) :
      ‖∫ z, (shiftFourierEval q (t + z + h) - shiftFourierEval q (t + z)) ∂ν‖ ≤ ε := by
    have htAbs : |t| ≤ |s - b| + R := by
      calc
        _ = |(t - (s - b)) + (s - b)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans ((add_le_add ht le_rfl).trans_eq (by ring))
    have htW : |t| ≤ W := htAbs.trans (by linarith only [hW, abs_nonneg h])
    have hhW : |h| ≤ W := by linarith only [hW, abs_nonneg (s - b), hR]
    have hthW : |t + h| ≤ W := (abs_add_le _ _).trans ((add_le_add htAbs le_rfl).trans hW)
    simp_rw [show ∀ z : ℝ, t + z + h = (t + h) + z from fun z => by ring]
    rw [integral_sub (integrable_shiftFourierEval_add hq (t + h)) (integrable_shiftFourierEval_add hq t)]
    change ‖B (t + h) - B t‖ ≤ ε
    rw [show B (t + h) - B t = ((B (t + h) - G (t + h)) + (G (t + h) - G t)) + (G t - B t) by ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_sub_rev (G t) (B t)]
    exact (add_le_add (add_le_add (hB _ hthW) (hTranslation t h htW hhW)) (hB t htW)).trans_eq (by
      unfold ε
      ring)
  exact norm_shiftFourierEval_sub_translate_le_of_local_gaussianAverage v b hq hκ hκSmooth hCut s h hR m hLocal

/-- The inverse heat estimate with the actual central GOE band, including
the uniform all-size translation error on the LSY shift window. -/
theorem exists_eventually_norm_shiftFourierEval_sub_translate_le_of_goeBandComparison {k : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) {Q : (Fin (k + 1) → ℝ) → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hQC : HasCompactSupport Q) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχC : HasCompactSupport χ) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      ∀ {q κ : ℝ → ℂ}, Integrable q → HasCompactSupport κ → ContDiff ℝ ∞ κ →
      (∀ᵐ ξ ∂volume, q ξ = 0 ∨ κ ξ = 1) →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) (b s h : ℝ) {R eCouple eChar : ℝ},
      0 < R → |s - b| + R + |h| ≤ 5 * (n : ℝ) ^ (δ / 2) → ∀ m : ℕ,
      (∀ t : ℝ, |t| ≤ 5 * (n : ℝ) ^ (δ / 2) →
        ‖(∫ y, shiftFourierEval q (t + y) ∂μ) -
          goeUnfoldedFactorialExpectation (goeCentralLabelTuples n k ⌊(n : ℝ) ^ δ⌋₊)
            (goeFourierBandTupleTest Q χ) t‖ ≤ eCouple) →
      (∀ᵐ ξ ∂volume, q ξ = 0 ∨
        ‖charFun μ (2 * Real.pi * ξ) - charFun (gaussianReal b v) (2 * Real.pi * ξ)‖ ≤ eChar) →
      ‖shiftFourierEval q (s + h) - shiftFourierEval q s‖ ≤
        (C * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 2 * eCouple + 2 * eChar * ∫ ξ, ‖q ξ‖) *
          (∫ y, ‖shiftInverseHeatKernel v κ y‖) +
        (2 * ∫ ξ, ‖q ξ‖) / R ^ m * ∫ y, |y| ^ m * ‖shiftInverseHeatKernel v κ y‖ := by
  obtain ⟨C, hC, hTranslate⟩ := exists_eventually_norm_goeFourierBandCentral_shift_add_sub_le hδ hδ' hQ hQC hχ hχC
  refine ⟨C, hC, ?_⟩
  filter_upwards [hTranslate] with n hN
  intro q κ hq hκ hκSmooth hCut μ _ v b s h R eCouple eChar hR hW m hCompare hChar
  exact norm_shiftFourierEval_sub_translate_le_of_comparison hq hκ hκSmooth hCut μ v b s h hR hW m
    (goeUnfoldedFactorialExpectation (goeCentralLabelTuples n k ⌊(n : ℝ) ^ δ⌋₊) (goeFourierBandTupleTest Q χ))
    hN hCompare hChar

end LevyProbe
