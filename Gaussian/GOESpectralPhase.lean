module

public import Gaussian.GOESpectralTraceSiteBounds
public import Gaussian.ShiftHelfferCentered
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! The characteristic weight and its actual Gaussian coordinate derivative. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace LevyProbe

/-- The characteristic weight of the centered finite-matrix spectral statistic. -/
def shiftSpectralPhase {n : ℕ} (μ : Measure (UpperEntries n)) (f : ℝ → ℝ)
    (s : ℝ) (w : UpperEntries n) : ℂ :=
  Complex.exp (Complex.ofReal (s * centeredShiftSpectralStatistic μ f w) * Complex.I)

theorem measurable_shiftSpectralPhase {n : ℕ} (μ : Measure (UpperEntries n))
    {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    Measurable (shiftSpectralPhase μ f s) := by
  have hC : Measurable (centeredShiftSpectralStatistic μ f) :=
    (measurable_shiftSpectralStatistic hf).sub_const _
  unfold shiftSpectralPhase
  fun_prop

theorem norm_shiftSpectralPhase {n : ℕ} (μ : Measure (UpperEntries n)) (f : ℝ → ℝ)
    (s : ℝ) (w : UpperEntries n) : ‖shiftSpectralPhase μ f s w‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Averaging the characteristic weight gives the characteristic function
of the centered statistic's actual pushforward law. -/
theorem integral_shiftSpectralPhase_eq_charFun {n : ℕ} (μ : Measure (UpperEntries n))
    {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    (∫ w, shiftSpectralPhase μ f s w ∂μ) =
      charFun (μ.map (centeredShiftSpectralStatistic μ f)) s := by
  have hZ : Measurable (centeredShiftSpectralStatistic μ f) :=
    (measurable_shiftSpectralStatistic hf).sub_const _
  have hE : Measurable (fun z : ℝ => Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I)) := by
    fun_prop
  rw [charFun_apply_real, integral_map hZ.aemeasurable hE.aestronglyMeasurable]
  simp only [shiftSpectralPhase, Complex.ofReal_mul]

/-- The derivative of the characteristic weight in one upper coordinate. -/
def shiftSpectralPhaseSiteDerivative {n : ℕ} (μ : Measure (UpperEntries n)) (f : ℝ → ℝ)
    (s : ℝ) (k : UpperIndex n) (w : UpperEntries n) : ℂ :=
  (Complex.I * (s : ℂ)) * shiftSpectralPhase μ f s w *
    Complex.ofReal (shiftSpectralStatisticSiteDerivative f k w)

theorem measurable_shiftSpectralPhaseSiteDerivative {n : ℕ} (μ : Measure (UpperEntries n))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hC : ∀ x, |deriv (deriv f) x| ≤ C) (s : ℝ) (k : UpperIndex n) :
    Measurable (shiftSpectralPhaseSiteDerivative μ f s k) :=
  ((measurable_shiftSpectralPhase μ hf.continuous.measurable s).const_mul _).mul
    (Complex.continuous_ofReal.measurable.comp (measurable_shiftSpectralStatisticSiteDerivative hf hC k))

theorem norm_shiftSpectralPhaseSiteDerivative_le {n : ℕ} (μ : Measure (UpperEntries n))
    {f : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |deriv f x| ≤ C)
    (s : ℝ) (k : UpperIndex n) (w : UpperEntries n) :
    ‖shiftSpectralPhaseSiteDerivative μ f s k w‖ ≤ |s| * (2 * C) := by
  unfold shiftSpectralPhaseSiteDerivative
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    norm_shiftSpectralPhase, one_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (abs_shiftSpectralStatisticSiteDerivative_le hC w k) (abs_nonneg _)

theorem hasDerivAt_shiftSpectralPhase_update {n : ℕ} (μ : Measure (UpperEntries n))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hC : ∀ x, |deriv (deriv f) x| ≤ C) (s : ℝ)
    (w : UpperEntries n) (k : UpperIndex n) (t : ℝ) :
    HasDerivAt (fun u => shiftSpectralPhase μ f s (Function.update w k u))
      (shiftSpectralPhaseSiteDerivative μ f s k (Function.update w k t)) t := by
  let F (u : ℝ) := centeredShiftSpectralStatistic μ f (Function.update w k u)
  let d := shiftSpectralStatisticSiteDerivative f k (Function.update w k t)
  have hF : HasDerivAt F d t :=
    (hasDerivAt_shiftSpectralStatistic_update hf hC w k t).sub_const _
  have hArg : HasDerivAt (fun u => Complex.ofReal (s * F u) * Complex.I)
      (Complex.ofReal (s*d) * Complex.I) t := by
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hF.const_mul s)).mul_const Complex.I
  have hOuter := HasFDerivAt.restrictScalars ℝ
    (Complex.hasDerivAt_exp (Complex.ofReal (s * F t) * Complex.I)).hasFDerivAt
  have h := hOuter.comp_hasDerivAt t hArg
  convert h using 1
  · rfl
  · change (Complex.I * (s : ℂ)) * Complex.exp (Complex.ofReal (s * F t) * Complex.I) *
      Complex.ofReal d = (Complex.ofReal (s*d) * Complex.I) *
        Complex.exp (Complex.ofReal (s * F t) * Complex.I)
    simp only [Complex.ofReal_mul]
    ring

/-- The phase derivative written in the form required by the GOE loop response. -/
theorem shiftSpectralPhaseSiteDerivative_eq_spectral {n : ℕ} (μ : Measure (UpperEntries n))
    (f : ℝ → ℝ) (s : ℝ) (w : UpperEntries n) (k : UpperIndex n) :
    shiftSpectralPhaseSiteDerivative μ f s k w = (if k.val.1 = k.val.2 then 1 else 2) *
      (Complex.I * (s : ℂ) * shiftSpectralPhase μ f s w) *
      realSymmetricSpectralMultiplier w
        (fun i => Complex.ofReal (deriv f (eigenvalue w i))) k.val.1 k.val.2 := by
  unfold shiftSpectralPhaseSiteDerivative shiftSpectralStatisticSiteDerivative
  rw [Complex.ofReal_mul, ofReal_re_realSymmetricSpectralMultiplier_ofReal]
  by_cases hk : k.val.1 = k.val.2 <;> simp only [hk, if_true, if_false] <;> push_cast <;> ring

end LevyProbe
