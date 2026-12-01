module

public import Gaussian.GOEStandardHerm
public import Gaussian.TraceFrobeniusLipschitz
import Gaussian.SmoothTraceResolvent
import Local.BulkSpectralVariation
import Gaussian.SchurFluctuationAveragingTraceMoment
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Distributions.Gaussian.Concentration

/-! Gaussian concentration of the normalized trace with its exact size factor. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Rigidity Set
open scoped NNReal Matrix.Norms.Frobenius

namespace LevyProbe

private theorem measureReal_stdGaussian_complex_norm_sub_integral_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (f : V → ℂ) {K : ℝ≥0}
    (hf : ContDiff ℝ 1 f) (hInt : Integrable f (stdGaussian V))
    (hLip : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian V).real {x | t ≤ ‖f x-(∫ y, f y ∂stdGaussian V)‖} ≤
      4*Real.exp (-t^2/(2*Real.pi^2*(K : ℝ)^2)) := by
  let μ := stdGaussian V
  let M := ∫ y, f y ∂μ
  let U := {x | t/2 ≤ |(f x).re-M.re|}
  let W := {x | t/2 ≤ |(f x).im-M.im|}
  have hRe : ContDiff ℝ 1 (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
  have hIm : ContDiff ℝ 1 (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
  have hReL : LipschitzWith K (fun x => (f x).re) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (by simpa only [dist_eq_norm] using hLip.dist_le_mul x y)
  have hImL : LipschitzWith K (fun x => (f x).im) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (by simpa only [dist_eq_norm] using hLip.dist_le_mul x y)
  have hMRe : (∫ y, (f y).re ∂μ) = M.re := integral_re hInt
  have hMIm : (∫ y, (f y).im ∂μ) = M.im := integral_im hInt
  have hU := TauCeti.Probability.measureReal_stdGaussian_setOf_le_abs_sub_integral_le hRe
    (fun x => norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hReL) (by positivity : 0 ≤ t/2)
  have hW := TauCeti.Probability.measureReal_stdGaussian_setOf_le_abs_sub_integral_le hIm
    (fun x => norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hImL) (by positivity : 0 ≤ t/2)
  rw [hMRe] at hU
  rw [hMIm] at hW
  have hSub : {x : V | t ≤ ‖f x-M‖} ⊆ U ∪ W := by
    intro x hx
    by_cases hr : x ∈ U
    · exact Or.inl hr
    by_cases hi : x ∈ W
    · exact Or.inr hi
    exfalso
    have hr' : |(f x).re-M.re| < t/2 := lt_of_not_ge hr
    have hi' : |(f x).im-M.im| < t/2 := lt_of_not_ge hi
    have h := Complex.norm_le_abs_re_add_abs_im (f x-M)
    rw [Complex.sub_re, Complex.sub_im] at h
    change t ≤ ‖f x-M‖ at hx
    linarith
  change μ.real {x | t ≤ ‖f x-M‖} ≤ _
  refine (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans ?_)
  refine (add_le_add hU hW).trans_eq ?_
  have hEq : -2*(t/2)^2/(Real.pi^2*(K : ℝ)^2) =
      -t^2/(2*Real.pi^2*(K : ℝ)^2) := by ring
  rw [hEq]
  ring

/-- Concentration around the expectation has the normalized standard
deviation scale `√s/(n*η²)`, for every real energy. -/
theorem measureReal_gaussianFrom_norm_traceResolvent_sub_integral_ge_le {n : ℕ}
    (hn : 0 < n) (u : UpperEntries n) {s E η : ℝ} (hs : 0 < s) (hη : 0 < η)
    {t : ℝ} (ht : 0 ≤ t) :
    let μ := gaussianFrom u s
    μ.real {x | t ≤ ‖traceResolvent x E η-(∫ y, traceResolvent y E η ∂μ)‖} ≤
      4*Real.exp (-((n : ℝ)^2*η^4*t^2)/(4*Real.pi^2*s)) := by
  intro μ
  let ν := stdGaussian (Herm ℝ n)
  let X := gaussianFromStandardHerm u s
  let T := fun y : UpperEntries n => traceResolvent y E η
  let F := T ∘ X
  let c := Real.sqrt s*Real.sqrt (2/(n : ℝ))
  let K : ℝ≥0 := (c/(Real.sqrt n*η^2)).toNNReal
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hN
  have hK : (K : ℝ) = c/(Real.sqrt n*η^2) := Real.coe_toNNReal _ (by positivity)
  have hX : ContDiff ℝ 1 X := contDiff_gaussianFromStandardHerm u s
  have hT : ContDiff ℝ 1 T := contDiff_traceResolvent E η hη.ne'
  have hF : ContDiff ℝ 1 F := hT.comp hX
  have hFInt : Integrable F ν :=
    (integrable_const η⁻¹).mono' hF.continuous.aestronglyMeasurable
      (ae_of_all _ fun A => norm_traceResolvent_le_inv_height hn (X A) E η hη)
  have hLip : LipschitzWith K F := by
    apply LipschitzWith.of_dist_le_mul
    intro A B
    rw [dist_eq_norm,dist_eq_norm,hK]
    change ‖traceResolvent (X A) E η-traceResolvent (X B) E η‖ ≤ _
    refine (norm_traceResolvent_sub_frobenius_le hn (X A) (X B) E hη).trans_eq ?_
    change ‖symmetricFill (gaussianFromStandardHerm u s A)-
      symmetricFill (gaussianFromStandardHerm u s B)‖/(Real.sqrt n*η^2) = _
    rw [norm_symmetricFill_gaussianFromStandardHerm_sub u s A B]
    unfold c
    ring
  have hMap : ν.map X = μ := map_gaussianFromStandardHerm u s
  have hXM := hX.continuous.measurable
  have hMean : (∫ A, F A ∂ν) = ∫ y, T y ∂μ := by
    rw [← hMap,integral_map hXM.aemeasurable hT.continuous.aestronglyMeasurable]
    rfl
  let Z := {x : UpperEntries n | t ≤ ‖T x-(∫ y, T y ∂μ)‖}
  have hZ : MeasurableSet Z :=
    measurableSet_le measurable_const
      ((hT.continuous.sub continuous_const).norm.measurable)
  have h := measureReal_stdGaussian_complex_norm_sub_integral_le F hF hFInt hLip ht
  rw [hMean] at h
  change ν.real (X ⁻¹' Z) ≤ _ at h
  rw [← map_measureReal_apply hXM hZ,hMap] at h
  change μ.real Z ≤ _
  refine h.trans_eq ?_
  have hKSq : (K : ℝ)^2 = 2*s/((n : ℝ)^2*η^4) := by
    rw [hK]
    unfold c
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hs.le,Real.sq_sqrt (by positivity : 0 ≤ 2/(n : ℝ)),
      Real.sq_sqrt hN.le]
    ring
  rw [hKSq]
  congr 2
  field_simp [hN.ne',hη.ne',hs.ne',Real.pi_pos.ne']
  <;> ring

end LevyProbe
