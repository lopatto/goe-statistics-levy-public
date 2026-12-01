module

public import Gaussian.ShiftFourier
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Localized Gaussian inversion for a compact range of the translation parameter. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal SchwartzMap

namespace LevyProbe

/-- An integrable Fourier amplitude gives a uniformly bounded inverse Fourier integral. -/
theorem norm_shiftFourierEval_le (q : ℝ → ℂ) (s : ℝ) :
    ‖shiftFourierEval q s‖ ≤ ∫ ξ, ‖q ξ‖ := by
  unfold shiftFourierEval
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [norm_mul, norm_shiftFourierPhase, one_mul]

theorem continuous_shiftFourierEval {q : ℝ → ℂ} (hq : Integrable q) :
    Continuous (shiftFourierEval q) := by
  unfold shiftFourierEval
  refine continuous_of_dominated (bound := fun ξ => ‖q ξ‖) ?_ ?_ hq.norm ?_
  · intro s
    exact (continuous_shiftFourierPhase.comp (show Continuous (fun ξ : ℝ => (ξ, s)) by fun_prop)
      ).aestronglyMeasurable.mul hq.aestronglyMeasurable
  · intro s
    exact ae_of_all _ fun ξ => by simp only [norm_mul, norm_shiftFourierPhase, one_mul, le_rfl]
  · exact ae_of_all _ fun ξ =>
      (continuous_shiftFourierPhase.comp (show Continuous (fun s : ℝ => (ξ, s)) by fun_prop)).mul
        continuous_const

/-- The inverse heat kernel from a smooth compact cutoff has all polynomial absolute moments. -/
theorem integrable_abs_pow_mul_shiftInverseHeatKernel (v : ℝ≥0) {κ : ℝ → ℂ}
    (hκ : HasCompactSupport κ) (hSmooth : ContDiff ℝ ∞ κ) (m : ℕ) :
    Integrable (fun y => |y| ^ m * ‖shiftInverseHeatKernel v κ y‖) := by
  obtain ⟨K, hK⟩ := exists_schwartz_shiftInverseHeatKernel v hκ hSmooth
  rw [← hK]
  simpa only [Real.norm_eq_abs] using K.integrable_pow_mul volume m

/-- `universalityperturbation2`: a local bound on the Gaussian averages controls the
original Fourier test. The averages are needed only for `|t - (s - b)| ≤ R`; the tail
is bounded using any absolute moment of the inverse heat kernel. The global amplitude
bound is just `∫ ‖q‖`. -/
theorem norm_shiftFourierEval_le_of_local_gaussianAverage (v : ℝ≥0) (b : ℝ)
    {q κ : ℝ → ℂ} (hq : Integrable q) (hκ : HasCompactSupport κ) (hSmooth : ContDiff ℝ ∞ κ)
    (hCut : ∀ᵐ ξ ∂volume, q ξ = 0 ∨ κ ξ = 1)
    (s : ℝ) {R ε : ℝ} (hR : 0 < R) (m : ℕ)
    (hLocal : ∀ t : ℝ, |t - (s - b)| ≤ R →
      ‖∫ z, shiftFourierEval q (t + z) ∂gaussianReal b v‖ ≤ ε) :
    ‖shiftFourierEval q s‖ ≤
      ε * (∫ y, ‖shiftInverseHeatKernel v κ y‖) +
      (∫ ξ, ‖q ξ‖) / R ^ m * ∫ y, |y| ^ m * ‖shiftInverseHeatKernel v κ y‖ := by
  let K := shiftInverseHeatKernel v κ
  let G (t : ℝ) := ∫ z, shiftFourierEval q (t + z) ∂gaussianReal b v
  let M := ∫ ξ, ‖q ξ‖
  let S : Set ℝ := Icc (-R) R
  have hK : Integrable K := integrable_shiftInverseHeatKernel v hκ hSmooth
  have hS : MeasurableSet S := measurableSet_Icc
  have hF := continuous_shiftFourierEval hq
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hMInt : Integrable (fun _ => M) (gaussianReal b v) := integrable_const M
  have hGcont : Continuous G := by
    unfold G
    refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ hMInt ?_
    · intro t
      exact (hF.comp (show Continuous (fun z : ℝ => t + z) by fun_prop)).aestronglyMeasurable
    · exact fun t => ae_of_all _ fun z => norm_shiftFourierEval_le q (t + z)
    · exact ae_of_all _ fun z => hF.comp (show Continuous (fun t : ℝ => t + z) by fun_prop)
  have hGbound (t : ℝ) : ‖G t‖ ≤ M := by
    unfold G
    apply (norm_integral_le_integral_norm _).trans
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hMInt
        (ae_of_all _ fun z => norm_shiftFourierEval_le q (t + z))
  let g (y : ℝ) := ‖K y‖ * ‖G (s - b - y)‖
  have hg : Integrable g := by
    refine (hK.norm.mul_const M).mono' (hK.norm.aestronglyMeasurable.mul
      ((hGcont.norm.comp (show Continuous (fun y : ℝ => s - b - y) by fun_prop)).aestronglyMeasurable)) ?_
    refine ae_of_all _ fun y => ?_
    have hy : 0 ≤ g y := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hy]
    exact mul_le_mul_of_nonneg_left (hGbound (s - b - y)) (norm_nonneg _)
  have hMoment : Integrable (fun y => |y| ^ m * ‖K y‖) :=
    integrable_abs_pow_mul_shiftInverseHeatKernel v hκ hSmooth m
  have hRp : 0 < R ^ m := pow_pos hR m
  have hNear : (∫ y in S, g y) ≤ ε * ∫ y, ‖K y‖ := by
    calc
      _ ≤ ∫ y in S, ε * ‖K y‖ := by
        refine setIntegral_mono_on hg.integrableOn (hK.norm.const_mul ε).integrableOn hS (fun y hy => ?_)
        have hy' : |s - b - y - (s - b)| ≤ R := by
          rw [show s - b - y - (s - b) = -y by ring, abs_neg, abs_le]
          exact hy
        rw [mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hLocal _ hy') (norm_nonneg _)
      _ ≤ ∫ y, ε * ‖K y‖ := by
        have hε : 0 ≤ ε := (norm_nonneg _).trans (hLocal (s - b) (by simp [hR.le]))
        exact setIntegral_le_integral (hK.norm.const_mul ε)
          (ae_of_all _ fun _ => mul_nonneg hε (norm_nonneg _))
      _ = _ := integral_const_mul ε _
  have hFar : (∫ y in Sᶜ, g y) ≤ M / R ^ m * ∫ y, |y| ^ m * ‖K y‖ := by
    calc
      _ ≤ ∫ y in Sᶜ, (M / R ^ m) * (|y| ^ m * ‖K y‖) := by
        refine setIntegral_mono_on hg.integrableOn (hMoment.const_mul _).integrableOn hS.compl
          (fun y hy => ?_)
        have hAbs : R ≤ |y| := le_of_not_ge (fun h => hy (abs_le.mp h))
        have hPow : R ^ m ≤ |y| ^ m := pow_le_pow_left₀ hR.le hAbs m
        calc
          g y ≤ ‖K y‖ * M := mul_le_mul_of_nonneg_left (hGbound _) (norm_nonneg _)
          _ = ((M / R ^ m) * R ^ m) * ‖K y‖ := by rw [div_mul_cancel₀ _ hRp.ne', mul_comm]
          _ ≤ ((M / R ^ m) * |y| ^ m) * ‖K y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hPow (div_nonneg hM hRp.le)) (norm_nonneg _)
          _ = _ := mul_assoc _ _ _
      _ ≤ ∫ y, (M / R ^ m) * (|y| ^ m * ‖K y‖) :=
        setIntegral_le_integral (hMoment.const_mul _)
          (ae_of_all _ fun _ => mul_nonneg (div_nonneg hM hRp.le) (by positivity))
      _ = _ := integral_const_mul _ _
  rw [← shiftFourierEval_inverse_gaussian v b hq hκ hSmooth hCut s]
  calc
    _ ≤ (∫ y, g y) := by
      simpa only [norm_mul, g, K, G] using (norm_integral_le_integral_norm
        (fun y => K y * G (s - b - y)) (μ := volume))
    _ = (∫ y in S, g y) + (∫ y in Sᶜ, g y) := (integral_add_compl hS hg).symm
    _ ≤ _ := add_le_add hNear hFar

/-- `universalityperturbation2`: an almost-constant Gaussian average on a window
controls the change of the original Fourier test under translation. -/
theorem norm_shiftFourierEval_sub_translate_le_of_local_gaussianAverage (v : ℝ≥0) (b : ℝ)
    {q κ : ℝ → ℂ} (hq : Integrable q) (hκ : HasCompactSupport κ) (hSmooth : ContDiff ℝ ∞ κ)
    (hCut : ∀ᵐ ξ ∂volume, q ξ = 0 ∨ κ ξ = 1)
    (s h : ℝ) {R ε : ℝ} (hR : 0 < R) (m : ℕ)
    (hLocal : ∀ t : ℝ, |t - (s - b)| ≤ R →
      ‖∫ z, (shiftFourierEval q (t + z + h) - shiftFourierEval q (t + z)) ∂gaussianReal b v‖ ≤ ε) :
    ‖shiftFourierEval q (s + h) - shiftFourierEval q s‖ ≤
      ε * (∫ y, ‖shiftInverseHeatKernel v κ y‖) +
      (2 * ∫ ξ, ‖q ξ‖) / R ^ m * ∫ y, |y| ^ m * ‖shiftInverseHeatKernel v κ y‖ := by
  let d (ξ : ℝ) := q ξ * (shiftFourierPhase ξ h - 1)
  have hBound (ξ : ℝ) : ‖d ξ‖ ≤ 2 * ‖q ξ‖ := by
    have hPhase : ‖shiftFourierPhase ξ h - 1‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      norm_num only [norm_shiftFourierPhase, norm_one]
    dsimp only [d]
    rw [norm_mul, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hPhase (norm_nonneg _)
  have hD : Integrable d := by
    have hPhase := continuous_shiftFourierPhase.comp
      (show Continuous (fun ξ : ℝ => (ξ, h)) by fun_prop)
    exact (hq.norm.const_mul 2).mono'
      (hq.aestronglyMeasurable.mul (hPhase.sub continuous_const).aestronglyMeasurable)
      (ae_of_all _ hBound)
  have hDCut : ∀ᵐ ξ ∂volume, d ξ = 0 ∨ κ ξ = 1 := by
    filter_upwards [hCut] with ξ hξ
    exact hξ.imp (fun hZero => by simp [d, hZero]) id
  have hDLocal (t : ℝ) (ht : |t - (s - b)| ≤ R) :
      ‖∫ z, shiftFourierEval d (t + z) ∂gaussianReal b v‖ ≤ ε := by
    simp_rw [d, ← shiftFourierEval_translate_sub hq]
    exact hLocal t ht
  have hMoment : 0 ≤ ∫ y, |y| ^ m * ‖shiftInverseHeatKernel v κ y‖ :=
    integral_nonneg fun _ => by positivity
  have hDInt : (∫ ξ, ‖d ξ‖) ≤ 2 * ∫ ξ, ‖q ξ‖ := by
    rw [← integral_const_mul]
    exact integral_mono hD.norm (hq.norm.const_mul 2) hBound
  rw [shiftFourierEval_translate_sub hq s h]
  refine (norm_shiftFourierEval_le_of_local_gaussianAverage v b hD hκ hSmooth hDCut s hR m hDLocal).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hDInt ((pow_pos hR m).le)) hMoment)

end LevyProbe
