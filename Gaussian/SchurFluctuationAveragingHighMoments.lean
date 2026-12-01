module

public import Gaussian.QuadraticTraceConcentration
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Positive integer moments from an exponential tail and the application to a frozen
complex Gaussian row quadratic form. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- A nonnegative random variable with tail at most `C * exp (-t)` has integrable
positive integer moments bounded by `C * k!`. -/
theorem integrable_pow_and_integral_pow_le_factorial_of_exp_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω → ℝ} (hF : Measurable F) (hNonneg : ∀ x, 0 ≤ F x)
    {C : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ t : ℝ, 0 < t → μ.real {x | t < F x} ≤ C * Real.exp (-t))
    {k : ℕ} (hk : 0 < k) :
    Integrable (fun x => F x ^ k) μ ∧
      (∫ x, F x ^ k ∂μ) ≤ C * (k.factorial : ℝ) := by
  let g (t : ℝ) := (k : ℝ) * t ^ (k - 1)
  let major (t : ℝ) := C * ((k : ℝ) * (Real.exp (-t) * t ^ (k - 1)))
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkAdd : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  have hkCast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
  have hInterval (a : ℝ) : (∫ t in 0..a, g t) = a ^ k := by
    simp only [g, intervalIntegral.integral_const_mul, integral_pow, hkAdd, zero_pow hk.ne',
      sub_zero]
    have hkCastAdd : (↑(k - 1) : ℝ) + 1 = (k : ℝ) := by rw [hkCast]; ring
    rw [hkCastAdd]
    field_simp
  have hgCont : Continuous g := continuous_const.mul (continuous_id.pow _)
  have hgNonneg : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact mul_nonneg hkR.le (pow_nonneg ht.le _)
  have hLayer := lintegral_comp_eq_lintegral_meas_lt_mul (g := g) μ
    (ae_of_all μ hNonneg) hF.aemeasurable
    (fun t _ => hgCont.intervalIntegrable _ _) hgNonneg
  simp_rw [hInterval] at hLayer
  have hMajorNonneg : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ major t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact mul_nonneg hC (mul_nonneg hkR.le (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.le _)))
  have hLean :
      (∫⁻ x, ENNReal.ofReal (F x ^ k) ∂μ) ≤
        ∫⁻ t in Ioi 0, ENNReal.ofReal (major t) := by
    rw [hLayer]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hEv : μ {x | t < F x} ≤ ENNReal.ofReal (C * Real.exp (-t)) := by
      exact (ENNReal.ofReal_toReal (measure_ne_top μ {x | t < F x})).symm.le.trans
        (ENNReal.ofReal_le_ofReal (hTail t ht'))
    calc
      μ {x | t < F x} * ENNReal.ofReal (g t) ≤
          ENNReal.ofReal (C * Real.exp (-t)) * ENNReal.ofReal (g t) :=
        by gcongr
      _ = ENNReal.ofReal (major t) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_pos _).le)]
        congr 1
        dsimp [g, major]
        ring
  have hExpIntegrable : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (k - 1)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_rpow
      (p := 1) (s := (k : ℝ) - 1) (by linarith) zero_lt_one
    simpa only [Real.rpow_one, ← hkCast, Real.rpow_natCast, mul_comm] using h
  have hMajorIntegrable : IntegrableOn major (Ioi 0) :=
    (hExpIntegrable.const_mul (k : ℝ)).const_mul C
  have hIntegralMajor : (∫ t in Ioi 0, major t) = C * (k.factorial : ℝ) := by
    simp only [major, integral_const_mul]
    have hGamma := Real.Gamma_eq_integral hkR
    rw [← hkCast] at hGamma
    simp only [Real.rpow_natCast] at hGamma
    rw [← hGamma, ← Real.Gamma_add_one hkR.ne', Real.Gamma_nat_eq_factorial]
  have hPowNonneg : 0 ≤ᵐ[μ] (fun x => F x ^ k) :=
    ae_of_all μ (fun x => pow_nonneg (hNonneg x) k)
  have hMajorFinite : (∫⁻ t in Ioi 0, ENNReal.ofReal (major t)) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hMajorIntegrable.aestronglyMeasurable
      hMajorNonneg).mpr hMajorIntegrable
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable (hF.pow_const k).aestronglyMeasurable
    hPowNonneg).mp ((lt_of_le_of_lt hLean hMajorFinite.lt_top).ne), ?_⟩
  rw [← hIntegralMajor,
    integral_eq_lintegral_of_nonneg_ae hPowNonneg (hF.pow_const k).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hMajorNonneg hMajorIntegrable.aestronglyMeasurable]
  exact ENNReal.toReal_mono hMajorFinite hLean

/-- Every positive integer moment of the centered frozen Gaussian row quadratic form
is bounded in terms of the Frobenius norm of its coefficient matrix. -/
theorem integrable_gaussianRow_quadraticTrace_pow_and_integral_le
    {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) {k : ℕ} (hk : 0 < k) :
    let μ := Measure.pi fun _ : J => gaussianReal 0 1
    Integrable (fun x => ‖realRowQuadraticForm A x - A.trace‖ ^ k) μ ∧
      (∫ x, ‖realRowQuadraticForm A x - A.trace‖ ^ k ∂μ) ≤
        2 * Real.exp 1 * (k.factorial : ℝ) *
          (200000 * Real.sqrt (∑ j, ∑ l, ‖A j l‖ ^ 2)) ^ k := by
  intro μ
  let B : ℝ := Real.sqrt (∑ j, ∑ l, ‖A j l‖ ^ 2)
  let a : ℝ := 200000 * B
  let X (x : J → ℝ) := ‖realRowQuadraticForm A x - A.trace‖
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  by_cases hZero : B = 0
  · have hSq : ∑ j, ∑ l, ‖A j l‖ ^ 2 = 0 := by
      have hs : B ^ 2 = ∑ j, ∑ l, ‖A j l‖ ^ 2 := Real.sq_sqrt (by positivity)
      rw [← hs, hZero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    have hA : A = 0 := by
      ext j l
      have hj := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg
        (fun i => Finset.sum_nonneg (fun q _ => sq_nonneg ‖A i q‖))).mp hSq) j
      have hl := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg
        (fun i => sq_nonneg ‖A j i‖)).mp hj) l
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hl)
    simp [hA, realRowQuadraticForm, hk.ne']
  have hBpos := lt_of_le_of_ne hB (Ne.symm hZero)
  have ha : 0 < a := mul_pos (by norm_num) hBpos
  let F (x : J → ℝ) := X x / a
  have hQ : Measurable (fun x : J → ℝ => realRowQuadraticForm A x) := by
    unfold realRowQuadraticForm dotProduct Matrix.mulVec
    have hX (j : J) : Measurable (fun x : J → ℝ => (x j : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j)
    exact Finset.measurable_fun_sum _ fun j _ => (hX j).mul
      (Finset.measurable_fun_sum _ fun l _ => measurable_const.mul (hX l))
  have hF : Measurable F := ((hQ.sub_const A.trace).norm).div_const _
  have hFnonneg (x : J → ℝ) : 0 ≤ F x := div_nonneg (norm_nonneg _) ha.le
  have hTail (t : ℝ) (_ : 0 < t) :
      μ.real {x | t < F x} ≤ (2 * Real.exp 1) * Real.exp (-t) := by
    by_cases ht : 1 ≤ t
    · have hL : 1 ≤ Real.sqrt t := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ht
      have hSet : {x : J → ℝ | t < F x} = {x | 200000 * t * B < X x} := by
        ext x
        simp only [mem_ofPred_eq, F, lt_div_iff₀ ha, a]
        rw [show t * (200000 * B) = 200000 * t * B by ring]
      rw [hSet]
      have h := measureReal_gaussianRow_quadraticTrace_log_deviation_le A hL
      rw [Real.sq_sqrt (zero_le_one.trans ht)] at h
      refine h.trans ?_
      have hExp : 1 ≤ Real.exp 1 := (Real.one_le_exp_iff).mpr zero_le_one
      gcongr
      linarith
    · refine measureReal_le_one.trans ?_
      rw [mul_assoc, ← Real.exp_add]
      have hExp : 1 ≤ Real.exp (1 + -t) := (Real.one_le_exp_iff).mpr (by linarith)
      linarith
  obtain ⟨hInt, hBound⟩ :=
    integrable_pow_and_integral_pow_le_factorial_of_exp_tail μ hF hFnonneg
      (by positivity) hTail hk
  have hScale (x : J → ℝ) : X x ^ k = a ^ k * F x ^ k := by
    rw [← mul_pow]
    change X x ^ k = (a * (X x / a)) ^ k
    field_simp
  change Integrable (fun x => X x ^ k) μ ∧
    (∫ x, X x ^ k ∂μ) ≤ 2 * Real.exp 1 * (k.factorial : ℝ) * a ^ k
  simp_rw [hScale]
  refine ⟨hInt.const_mul _, ?_⟩
  rw [integral_const_mul, mul_comm (2 * Real.exp 1 * (k.factorial : ℝ))]
  exact mul_le_mul_of_nonneg_left hBound (pow_nonneg ha.le _)

end LevyProbe
