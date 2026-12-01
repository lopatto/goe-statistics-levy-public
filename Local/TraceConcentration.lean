module

public import Local.ConcentrationProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Real and complex concentration of the normalized resolvent trace. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace LevyProbe

private theorem lipschitzWith_re : LipschitzWith 1 Complex.re :=
  lipschitzWith_iff_norm_sub_le.2 fun z w => by
    simpa [Real.norm_eq_abs, Complex.sub_re] using Complex.abs_re_le_norm (z-w)

private theorem lipschitzWith_im : LipschitzWith 1 Complex.im :=
  lipschitzWith_iff_norm_sub_le.2 fun z w => by
    simpa [Real.norm_eq_abs, Complex.sub_im] using Complex.abs_im_le_norm (z-w)

private theorem traceResolvent_re_eq_average {n : ℕ} (x : UpperEntries n) (E η : ℝ) :
    (traceResolvent x E η).re = diagonalTestAverage x E η Complex.re := by
  have hn : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  unfold traceResolvent diagonalTestAverage
  rw [div_eq_mul_inv, hn, ← Complex.ofReal_inv, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum, div_eq_mul_inv]

private theorem traceResolvent_im_eq_average {n : ℕ} (x : UpperEntries n) (E η : ℝ) :
    (traceResolvent x E η).im = diagonalTestAverage x E η Complex.im := by
  have hn : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  unfold traceResolvent diagonalTestAverage
  rw [div_eq_mul_inv, hn, ← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.im_sum, div_eq_mul_inv]

private theorem integrable_trace {n : ℕ} (μ : Measure (UpperEntries n)) [IsFiniteMeasure μ]
    (E η : ℝ) (hη : 0 < η) : Integrable (fun x => traceResolvent x E η) μ := by
  have hEntry (j : Fin n) : Integrable (fun x : UpperEntries n => diagonalResolvent x j E η) μ :=
    (integrable_const (1/η)).mono'
      (continuous_resolventEntry j j E η hη.ne').aestronglyMeasurable
      (ae_of_all _ fun x => norm_diagonalResolvent_le_inv x j E η hη)
  unfold traceResolvent
  exact (integrable_finsetSum _ (fun j _ => hEntry j)).div_const _

/-- `mnexpectationnearmnimaginary`: imaginary trace concentration at every deviation. -/
theorem measureReal_abs_im_traceResolvent_sub_integral_le {n : ℕ} (hn : 0 < n)
    (μ : UpperIndex n → Measure ℝ) [∀ a, IsProbabilityMeasure (μ a)]
    (E η : ℝ) (hη : 0 < η) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |(traceResolvent x E η).im -
      ∫ y, (traceResolvent y E η).im ∂(Measure.pi μ)|} ≤
      2 * Real.exp (-(n : ℝ)*η^2*t^2/8) := by
  have h := measureReal_abs_diagonalTestAverage_sub_integral_le_of_upper_product hn μ E η hη
    (L := 1) (by norm_num) lipschitzWith_im ht
  simp only [traceResolvent_im_eq_average]
  simpa only [NNReal.coe_one, one_pow, mul_one] using h

private theorem norm_ge_imp_projection_ge (z : ℂ) {t : ℝ} (ht : 0 ≤ t) (hz : t ≤ ‖z‖) :
    t/Real.sqrt 2 ≤ |z.re| ∨ t/Real.sqrt 2 ≤ |z.im| := by
  by_contra! h
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hd : 0 ≤ t/Real.sqrt 2 := div_nonneg ht hsqrt.le
  have hre : z.re ^ 2 < (t/Real.sqrt 2)^2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg z.re) hd).2 h.1
  have him : z.im ^ 2 < (t/Real.sqrt 2)^2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg z.im) hd).2 h.2
  have hz' : t^2 ≤ ‖z‖^2 := pow_le_pow_left₀ ht hz _
  rw [Complex.sq_norm, Complex.normSq_apply] at hz'
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hre him
  nlinarith only [hre, him, hz']

/-- `mnexpectationnearmnimaginary`: complex trace concentration at every deviation. -/
theorem measureReal_norm_traceResolvent_sub_integral_le {n : ℕ} (hn : 0 < n)
    (μ : UpperIndex n → Measure ℝ) [∀ a, IsProbabilityMeasure (μ a)]
    (E η : ℝ) (hη : 0 < η) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ ‖traceResolvent x E η -
      ∫ y, traceResolvent y E η ∂(Measure.pi μ)‖} ≤
      4 * Real.exp (-(n : ℝ)*η^2*t^2/16) := by
  let P := Measure.pi μ
  let m (x : UpperEntries n) := traceResolvent x E η
  let d := t/Real.sqrt 2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hInt : Integrable m P := integrable_trace P E η hη
  have hRe : (∫ y, (m y).re ∂P) = (∫ y, m y ∂P).re := integral_re hInt
  have hIm : (∫ y, (m y).im ∂P) = (∫ y, m y ∂P).im := integral_im hInt
  let U := {x : UpperEntries n | d ≤ |(m x).re - ∫ y, (m y).re ∂P|}
  let V := {x : UpperEntries n | d ≤ |(m x).im - ∫ y, (m y).im ∂P|}
  have hSub : {x : UpperEntries n | t ≤ ‖m x - ∫ y, m y ∂P‖} ⊆ U ∪ V := by
    intro x hx
    have h := norm_ge_imp_projection_ge (m x - ∫ y, m y ∂P) ht hx
    simpa only [U,V, Set.mem_union, Set.mem_ofPred_eq, Complex.sub_re, Complex.sub_im, hRe, hIm]
      using h
  have hU : P.real U ≤ 2 * Real.exp (-(n : ℝ)*η^2*d^2/8) := by
    have h := measureReal_abs_diagonalTestAverage_sub_integral_le_of_upper_product hn μ E η hη
      (L := 1) (by norm_num) lipschitzWith_re hd
    simpa only [U, m, P, traceResolvent_re_eq_average, NNReal.coe_one, one_pow, mul_one] using h
  have hV : P.real V ≤ 2 * Real.exp (-(n : ℝ)*η^2*d^2/8) :=
    measureReal_abs_im_traceResolvent_sub_integral_le hn μ E η hη hd
  change P.real {x | t ≤ ‖m x - ∫ y, m y ∂P‖} ≤ _
  refine (measureReal_mono hSub).trans ((measureReal_union_le U V).trans
    ((add_le_add hU hV).trans_eq ?_))
  have hExp : -(n : ℝ)*η^2*d^2/8 = -(n : ℝ)*η^2*t^2/16 := by
    dsimp [d]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hExp]
  ring

/-- `mnexpectationnearmnimaginary`: the manuscript's exact logarithmic deviations. -/
theorem traceResolvent_log_concentration {n : ℕ} (hn : 0 < n) (μ : UpperIndex n → Measure ℝ)
    [∀ a, IsProbabilityMeasure (μ a)] (E η : ℝ) (hη : 0 < η) :
    let P := Measure.pi μ
    let t := 4 * Real.log n / (Real.sqrt n * η)
    P.real {x | t < ‖traceResolvent x E η - ∫ y, traceResolvent y E η ∂P‖} ≤
      4 * Real.exp (-(Real.log n)^2) ∧
    P.real {x | t < |(traceResolvent x E η).im - ∫ y, (traceResolvent y E η).im ∂P|} ≤
      2 * Real.exp (-(Real.log n)^2) := by
  let P := Measure.pi μ
  let t := 4 * Real.log n / (Real.sqrt n * η)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hScale : -(n : ℝ)*η^2*t^2/16 = -(Real.log n)^2 := by
    dsimp [t]
    rw [div_pow, mul_pow (Real.sqrt n), Real.sq_sqrt hN.le]
    field_simp
    ring
  have hM := measureReal_norm_traceResolvent_sub_integral_le hn μ E η hη ht
  have hIm := measureReal_abs_im_traceResolvent_sub_integral_le hn μ E η hη ht
  have hMsub : {x : UpperEntries n | t < ‖traceResolvent x E η - ∫ y, traceResolvent y E η ∂P‖} ⊆
      {x : UpperEntries n | t ≤ ‖traceResolvent x E η - ∫ y, traceResolvent y E η ∂P‖} :=
    by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact hx.le
  have hIsub : {x : UpperEntries n | t < |(traceResolvent x E η).im - ∫ y, (traceResolvent y E η).im ∂P|} ⊆
      {x : UpperEntries n | t ≤ |(traceResolvent x E η).im - ∫ y, (traceResolvent y E η).im ∂P|} :=
    by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact hx.le
  constructor
  · rw [hScale] at hM
    exact (measureReal_mono hMsub).trans hM
  · refine (measureReal_mono hIsub).trans (hIm.trans ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    rw [← hScale]
    nlinarith only [mul_nonneg (mul_nonneg hN.le (sq_nonneg η)) (sq_nonneg t)]

end LevyProbe
