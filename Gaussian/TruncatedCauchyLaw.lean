module

public import Gaussian.TruncatedCauchyAnnulus
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Gaussian.ProbabilityCharFunLimit
import Mathlib.Topology.Algebra.Order.Field

/-! The probability law and convolution semigroup for the cutoff Cauchy exponent. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace LevyProbe

/-- `universalityperturbation2`: removing the inner cutoff gives the
cutoff characteristic function, independently of the choice of sequence. -/
theorem tendsto_charFun_truncatedCauchyAnnulusLaw (time density cutoff : ℝ≥0)
    {inner : ℕ → ℝ} (hInner : ∀ n, 0 < inner n) (hOrder : ∀ n, inner n < cutoff)
    (hInnerLimit : Tendsto inner atTop (𝓝 0)) (frequency : ℝ) :
    Tendsto (fun n => charFun (truncatedCauchyAnnulusLaw time density (inner n) cutoff) frequency)
      atTop (𝓝 (Complex.exp (-(time : ℝ) * truncatedCauchySymbol density cutoff frequency))) := by
  have hSymbolLimit : Tendsto (fun n => truncatedCauchySymbol density (inner n) frequency)
      atTop (𝓝 0) := by
    have hUpper : Tendsto (fun n => (density : ℝ) * frequency ^ 2 * inner n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hInnerLimit.const_mul ((density : ℝ) * frequency ^ 2)
    exact squeeze_zero (fun n => truncatedCauchySymbol_nonneg density.coe_nonneg (hInner n).le frequency)
      (fun n => truncatedCauchySymbol_le density.coe_nonneg (hInner n).le frequency) hUpper
  have hExp : Continuous (fun r : ℝ => Complex.exp (-(time : ℝ) * r)) := by fun_prop
  have hLimit := hExp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := truncatedCauchySymbol density cutoff frequency)).sub hSymbolLimit)
  have hChar (n : ℕ) : charFun (truncatedCauchyAnnulusLaw time density (inner n) cutoff) frequency =
      Complex.exp (-(time : ℝ) * (truncatedCauchySymbol density cutoff frequency -
        truncatedCauchySymbol density (inner n) frequency)) :=
    charFun_truncatedCauchyAnnulusLaw time density (hInner n) (hOrder n) frequency
  simp only [hChar]
  simpa only [Function.comp_def, Complex.ofReal_sub, sub_zero] using hLimit

/-- `universalityperturbation2`: the cutoff Cauchy law exists as the
characteristic-function limit of the annular compound-Poisson laws. -/
theorem exists_truncatedCauchyLaw (time density cutoff : ℝ≥0) :
    ∃ μ : ProbabilityMeasure ℝ, ∀ frequency : ℝ,
      charFun μ frequency = Complex.exp (-(time : ℝ) * truncatedCauchySymbol density cutoff frequency) := by
  rcases eq_or_ne cutoff 0 with rfl | hCutoff
  · refine ⟨(Measure.dirac (0 : ℝ)).toProbabilityMeasure, ?_⟩
    intro frequency
    change charFun (Measure.dirac (0 : ℝ)) frequency = _
    simp [truncatedCauchySymbol, charFun_dirac]
  have hCutoffPos : 0 < (cutoff : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hCutoff
  let inner (n : ℕ) : ℝ := (cutoff : ℝ) / ((n : ℝ) + 2)
  have hInner (n : ℕ) : 0 < inner n := by dsimp [inner]; positivity
  have hOrder (n : ℕ) : inner n < cutoff := by
    dsimp [inner]
    exact div_lt_self hCutoffPos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let μ (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨truncatedCauchyAnnulusLaw time density (inner n) cutoff,
      truncatedCauchyAnnulusLaw_probability time density (hInner n) (hOrder n)⟩
  let φ (frequency : ℝ) :=
    Complex.exp (-(time : ℝ) * truncatedCauchySymbol density cutoff frequency)
  have hSymbolCont := continuous_truncatedCauchySymbol density cutoff.coe_nonneg
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hDenom : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hInnerLimit : Tendsto inner atTop (𝓝 0) := hDenom.const_div_atTop _
  exact exists_probabilityMeasure_of_charFun_limit (μ := μ) hφ.continuousAt
    (tendsto_charFun_truncatedCauchyAnnulusLaw time density cutoff hInner hOrder hInnerLimit)

/-- `universalityperturbation2`: probability semigroup of the cutoff equation
in LSY v4 (3.88), prior to its density representation. -/
def truncatedCauchyLaw (time density cutoff : ℝ≥0) : ProbabilityMeasure ℝ :=
  Classical.choose (exists_truncatedCauchyLaw time density cutoff)

theorem charFun_truncatedCauchyLaw (time density cutoff : ℝ≥0) (frequency : ℝ) :
    charFun (truncatedCauchyLaw time density cutoff) frequency =
      Complex.exp (-(time : ℝ) * truncatedCauchySymbol density cutoff frequency) :=
  Classical.choose_spec (exists_truncatedCauchyLaw time density cutoff) frequency

/-- `universalityperturbation2`: the finite approximations converge
weakly to the uniquely specified cutoff law. -/
theorem tendsto_truncatedCauchyAnnulusLaw (time density cutoff : ℝ≥0)
    {inner : ℕ → ℝ} (hInner : ∀ n, 0 < inner n) (hOrder : ∀ n, inner n < cutoff)
    (hInnerLimit : Tendsto inner atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => (⟨truncatedCauchyAnnulusLaw time density (inner n) cutoff,
      truncatedCauchyAnnulusLaw_probability time density (hInner n) (hOrder n)⟩ : ProbabilityMeasure ℝ))
    atTop (𝓝 (truncatedCauchyLaw time density cutoff)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro frequency
  rw [charFun_truncatedCauchyLaw]
  exact tendsto_charFun_truncatedCauchyAnnulusLaw time density cutoff hInner hOrder hInnerLimit frequency

theorem truncatedCauchyLaw_time_zero (density cutoff : ℝ≥0) :
    (truncatedCauchyLaw 0 density cutoff : Measure ℝ) = Measure.dirac 0 := by
  apply Measure.ext_of_charFun
  funext frequency
  rw [charFun_truncatedCauchyLaw]
  simp [charFun_dirac]

/-- `universalityperturbation2`: time addition corresponds to convolution
for the cutoff Cauchy probability law. -/
theorem truncatedCauchyLaw_conv (s t density cutoff : ℝ≥0) :
    (truncatedCauchyLaw s density cutoff : Measure ℝ) ∗
      (truncatedCauchyLaw t density cutoff : Measure ℝ) =
      (truncatedCauchyLaw (s + t) density cutoff : Measure ℝ) := by
  apply Measure.ext_of_charFun
  funext frequency
  rw [charFun_conv, charFun_truncatedCauchyLaw, charFun_truncatedCauchyLaw,
    charFun_truncatedCauchyLaw, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end LevyProbe
