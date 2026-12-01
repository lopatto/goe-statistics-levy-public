module

public import Gaussian.DeformedShiftHighTraceSmallTime
public import Gaussian.GOECharacteristicCovariance
public import Gaussian.GOEShiftComplexLoop
import Gaussian.GOEConditioning
import Gaussian.GOEStart
import Gaussian.DeformedShiftNativeDerivativeBounds
import Mathlib.Analysis.Complex.Liouville

/-! The original characteristic covariance is small at fixed nonreal
height under the same high-height Schur law. The bound is global in energy. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace LevyProbe

/-- The full, unsolved covariance and its Cauchy derivative retain the
square-root-time gain uniformly in every spatial argument. -/
theorem eventually_norm_deformedShiftComplexCovariance_le_large_height
    {h : ℝ} (hh : 0 < h) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n)
      (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0) (t : ℝ),
      (n : ℝ)⁻¹ ≤ t → t ≤ min 1 (h^2/4) →
      ∀ (W : UpperEntries n → ℂ), Measurable W → (∀ w, ‖W w‖ ≤ 1) →
      let Z := shiftComplexResolventCovariance (gaussianFrom u t) W
      let D := C*Real.sqrt t*(Real.log n)^4
      (∀ z : ℂ, h ≤ |z.im| → ‖Z z‖ ≤ D/|z.im|) ∧
        (∀ z : ℂ, 2*h ≤ |z.im| → ‖deriv Z z‖ ≤ 4*D/|z.im|^2) := by
  obtain ⟨C,hC,hTrace⟩ := eventually_integral_norm_sq_trace_sub_freeStieltjesComplex_le_large_height_smallTime hh
  have hLog : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 0
  refine ⟨2*Real.sqrt C,by positivity,?_⟩
  filter_upwards [hTrace,eventually_gt_atTop (0:ℕ),hLog] with n hTrace hn hLog
  intro u hu t ht₀ ht₁ W hW hWb Z D
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht : 0 < t := (inv_pos.mpr hN).trans_le ht₀
  have hD : 0 ≤ D := by unfold D; positivity
  have hZ (z : ℂ) (hz : h ≤ |z.im|) : ‖Z z‖ ≤ D/|z.im| := by
    let m (w : UpperEntries n) := traceResolvent w z.re z.im
    let a := |z.im|
    let b := deformedFreeStieltjesComplex u t z
    let X (w : UpperEntries n) := m w-b
    have ha : 0 < a := hh.trans_le hz
    have hz₀ := abs_pos.mp ha
    have hM : MemLp m 2 μ := (memLp_const (a⁻¹:ℝ)).of_le
      ((continuous_traceResolvent z.re z.im hz₀).measurable.aestronglyMeasurable) (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (by positivity)]
        rcases lt_or_gt_of_ne hz₀ with hnz | hpz
        · have hR : m w = conj (traceResolvent w z.re (-z.im)) := by
            simpa only [m,neg_neg] using traceResolvent_reflect_height w z.re (-z.im)
          rw [hR,Complex.norm_conj,show a = -z.im from abs_of_neg hnz]
          exact norm_traceResolvent_le_inv_height hn w z.re (-z.im) (neg_pos.mpr hnz)
        · rw [show a = z.im from abs_of_pos hpz]
          exact norm_traceResolvent_le_inv_height hn w z.re z.im hpz)
    have hX : MemLp X 2 μ := hM.sub (memLp_const b)
    have hL₁ : (∫ w, ‖X w‖ ∂μ) ≤ Real.sqrt (∫ w, ‖X w‖^2 ∂μ) := by
      have hConj : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
      have h := integral_mul_norm_le_Lp_mul_Lq hConj
        (show MemLp X (ENNReal.ofReal (2:ℝ)) μ by simpa using hX)
        (show MemLp (fun _ : UpperEntries n => (1:ℂ)) (ENNReal.ofReal (2:ℝ)) μ from memLp_const _)
      simpa only [norm_one,one_pow,mul_one,Real.one_rpow,integral_const,probReal_univ,one_smul,
        one_div,Real.sqrt_eq_rpow,Real.rpow_two] using h
    have hMoment : Real.sqrt (∫ w, ‖X w‖^2 ∂μ) ≤
        Real.sqrt C*Real.sqrt t*(Real.log n)^4/((n : ℝ)*a) := by
      refine (Real.sqrt_le_sqrt (hTrace u hu t ht₀ ht₁ z hz)).trans_eq ?_
      rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity : 0 ≤ C*t),
        Real.sqrt_mul hC.le,
        show (Real.log n)^8 = ((Real.log n)^4)^2 by ring,Real.sqrt_sq (by positivity),
        Real.sqrt_mul (sq_nonneg (n : ℝ)),Real.sqrt_sq hN.le,Real.sqrt_sq ha.le]
    have hZeq := shiftComplexResolventCovariance_eq_height (μ := μ) hW zero_le_one hWb z.re hz₀
    rw [Complex.re_add_im,shiftResolventCovariance_eq_nat_mul_complexBilinearCovariance hn] at hZeq
    change Z z = (n : ℂ)*complexBilinearCovariance μ W m at hZeq
    rw [hZeq,← complexBilinearCovariance_sub_const_right (hM.integrable (by norm_num)) hW hWb b,
      norm_mul,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_complexBilinearCovariance_le
      (hX.integrable (by norm_num)) hWb).trans (mul_le_mul_of_nonneg_left (hL₁.trans hMoment)
        (by norm_num))) hN.le).trans_eq ?_
    unfold D
    field_simp [hN.ne',ha.ne'] <;> ring
  refine ⟨hZ,?_⟩
  intro z hz
  let a := |z.im|
  let r := a/2
  have ha : 0 < a := (mul_pos (by norm_num) hh).trans_le hz
  have hr : 0 < r := half_pos ha
  have hhR : h ≤ r := by unfold r a; linarith only [hz]
  have hHalf (v : ℂ) (hv : v ∈ Metric.closedBall z r) : r ≤ |v.im| :=
    half_abs_im_le_of_mem_closedBall hv
  have hNreal (v : ℂ) (hv : v ∈ Metric.closedBall z r) : v.im ≠ 0 :=
    abs_pos.mp (hr.trans_le (hHalf v hv))
  have hDiff := differentiableOn_shiftComplexResolventCovariance (μ := μ) hW zero_le_one hWb
  have hD' : DifferentiableOn ℂ Z (Metric.closedBall z r) := fun v hv => hDiff v (hNreal v hv)
      |>.mono (fun _ h => hNreal _ h)
  have hC' : DiffContOnCl ℂ Z (Metric.ball z r) := by
    refine ⟨hD'.mono Metric.ball_subset_closedBall,?_⟩
    rw [closure_ball z hr.ne']
    exact hD'.continuousOn
  have hB (v : ℂ) (hv : v ∈ Metric.sphere z r) : ‖Z v‖ ≤ D/r := by
    have hV := hHalf v (Metric.sphere_subset_closedBall hv)
    exact (hZ v (hhR.trans hV)).trans (div_le_div_of_nonneg_left hD hr hV)
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hC' hB).trans_eq ?_
  unfold r a
  ring

end LevyProbe
