module

public import Gaussian.SchurFluctuationAveragingActual
public import Gaussian.SchurFluctuationAveragingDiagonal
import Gaussian.SchurFluctuationAveragingResponse
import Gaussian.GOEConditioning

/-! The averaged full Schur error at the microscopic mean-square scale. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The trace correction caused by replacing the true minor trace by the full
trace in the Schur denominator. -/
def gaussianSchurRankCorrection {n : ℕ} (y : UpperEntries n) (s : ℝ) (i : Fin n)
    (E η : ℝ) : ℂ :=
  (s : ℂ)*(traceResolvent y E η-normalizedMinorResolventTrace y i E η)

/-- The exact true-minor rank correction has the inverse-size height bound. -/
theorem norm_gaussianSchurRankCorrection_le {n : ℕ} (hn : 0 < n)
    (y : UpperEntries n) {s : ℝ} (hs : 0 ≤ s) (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    ‖gaussianSchurRankCorrection y s i E η‖ ≤ 2*s/((n : ℝ)*η) := by
  unfold gaussianSchurRankCorrection
  rw [normalizedMinorResolventTrace_eq_activeTrace y i E η hη.ne',norm_mul,Complex.norm_of_nonneg hs]
  have h := norm_traceResolvent_sub_active_le hn y {i} E η hη
  simp only [Finset.card_singleton,Nat.cast_one,mul_one] at h
  exact (mul_le_mul_of_nonneg_left h hs).trans_eq (by ring)

/-- The full Schur error has an actual square-integrable Gaussian realization. -/
theorem memLp_deformedDiagonalSchurError {n : ℕ} (u : UpperEntries n)
    {s : ℝ} (hs : 0 ≤ s) (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    MemLp (fun y => deformedDiagonalSchurError u y s i E η) 2 (gaussianFrom u s) := by
  let μ := gaussianFrom u s
  have hD : MemLp (fun y => (gaussianDiagonalIncrement u y i : ℂ)) 2 μ :=
    ((memLp_gaussianFrom_coordinate u s (rowUpperIndex i i) (by norm_num)).sub
      (memLp_const (symmetricFill u i i))).ofReal
  have hZ := memLp_gaussianSchurFluctuation u s i ∅ E η hη
  have hT : Measurable (fun y : UpperEntries n => traceResolvent y E η) := by
    unfold traceResolvent
    exact (Finset.measurable_fun_sum _ fun j _ =>
      (continuous_resolventEntry j j E η hη.ne').measurable).div_const _
  have hM : Measurable (fun y : UpperEntries n => normalizedMinorResolventTrace y i E η) := by
    unfold normalizedMinorResolventTrace Matrix.trace
    simp_rw [← excludedSchurCoefficient_empty _ i E η hη.ne']
    exact (Finset.measurable_fun_sum _ fun j _ =>
      measurable_excludedSchurCoefficient i ∅ j j E η hη.ne').div_const _
  have hB : Measurable (fun y : UpperEntries n => gaussianSchurRankCorrection y s i E η) :=
    (hT.sub hM).const_mul _
  have hInt : MemLp (fun y => gaussianSchurRankCorrection y s i E η) 2 μ := by
    refine (memLp_const (2*s/((n : ℝ)*η))).of_le hB.aestronglyMeasurable
      (Filter.Eventually.of_forall ?_)
    intro y
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_gaussianSchurRankCorrection_le (Nat.zero_lt_of_lt i.isLt) y hs i E η hη
  have h := (hD.sub hZ).add hInt
  change MemLp (fun y => (gaussianDiagonalIncrement u y i : ℂ) -
    gaussianSchurFluctuation y s i ∅ E η+gaussianSchurRankCorrection y s i E η) 2 μ at h
  simpa only [deformedDiagonalSchurError_eq_fluctuation u _ s i E η hη.ne',
    gaussianDiagonalIncrement,gaussianSchurRankCorrection] using h

/-- The rank correction in a normalized characteristic average is bounded
pointwise at the microscopic scale. -/
theorem norm_gaussianSchurRankPoleAverage_le {n : ℕ} (hn : 0 < n)
    (u y : UpperEntries n) {s : ℝ} (hs : 0 ≤ s) (E η : ℝ) (hη : 0 < η)
    {w : ℂ} (hw : 0 < w.im) {c A : ℝ} (hc : 0 < c) (hcw : c*s ≤ w.im)
    (hA : 0 ≤ A) (hTrace : (stieltjesVector (fun i => symmetricFill u i i) w).im ≤ A) :
    ‖∑ i, ((inversePole (fun j => symmetricFill u j j) w i)^2/(n : ℂ)) *
      gaussianSchurRankCorrection y s i E η‖ ≤ (2*A/c)*((n : ℝ)*η)⁻¹ := by
  let g (i : Fin n) := inversePole (fun j => symmetricFill u j j) w i
  let b (i : Fin n) := gaussianSchurRankCorrection y s i E η
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB (i : Fin n) : ‖b i‖ ≤ 2*s/((n : ℝ)*η) :=
    norm_gaussianSchurRankCorrection_le hn y hs i E η hη
  have h₂ := (averagingInversePole_weight_bounds hn (fun i => symmetricFill u i i) hw hTrace).1
  have hsRatio : s/w.im ≤ c⁻¹ :=
    (div_le_iff₀ hw).2 (by
      have h := mul_le_mul_of_nonneg_left hcw (inv_nonneg.mpr hc.le)
      rwa [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at h)
  change ‖∑ i, ((g i)^2/(n : ℂ))*b i‖ ≤ _
  calc
    _ ≤ ∑ i, ‖((g i)^2/(n : ℂ))*b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (‖g i‖^2/(n : ℝ))*(2*s/((n : ℝ)*η)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hB i) (by positivity)
    _ = ((∑ i, ‖g i‖^2)/(n : ℝ))*(2*s/((n : ℝ)*η)) := by
      rw [← Finset.sum_mul,← Finset.sum_div]
    _ ≤ ((A*(n : ℝ)/w.im)/(n : ℝ))*(2*s/((n : ℝ)*η)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ hN.le) (by positivity)
    _ = (2*A*((n : ℝ)*η)⁻¹)*(s/w.im) := by field_simp [hN.ne',hη.ne',hw.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsRatio (by positivity)).trans_eq (by ring)

private theorem norm_sq_sub_add_le (d z b : ℂ) :
    ‖d-z+b‖^2 ≤ 3*(‖d‖^2+‖z‖^2+‖b‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le (d-z) b).trans (add_le_add (norm_sub_le d z) le_rfl)) 2).trans ?_
  nlinarith only [sq_nonneg (‖d‖-‖z‖),sq_nonneg (‖d‖-‖b‖),sq_nonneg (‖z‖-‖b‖)]

/-- For `universalityperturbation2`, the full averaged Schur error has the
microscopic mean-square scale under the weak trace good-event hypothesis. -/
theorem integral_norm_sq_deformedDiagonalSchurErrorPoleAverage_le {n : ℕ}
    (hn : 0 < n) (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s : ℝ} (hs : 0 ≤ s) (E η : ℝ) (hη : 0 < η) (hNη : 1 ≤ (n : ℝ)*η)
    (w m : ℂ) (hηw : η ≤ w.im) {c A R : ℝ} (hc : 0 < c) (hcw : c*s ≤ w.im)
    (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hwTrace : (stieltjesVector (fun i => symmetricFill u i i) w).im ≤ A)
    (hm : m.im ≤ A) {bad : Set (UpperEntries n)} (hbad : MeasurableSet bad)
    (hp : (gaussianFrom u s).real bad ≤ η)
    (hTrace : ∀ y ∉ bad, ‖traceResolvent y E η-m‖ ≤ R) :
    (∫ y, ‖∑ i, ((inversePole (fun j => symmetricFill u j j) w i)^2/(n : ℂ)) *
      deformedDiagonalSchurError u y s i E η‖^2 ∂(gaussianFrom u s)) ≤
      3*(2*A/c + 2*A*(A+R+3+A)/c^2 + (2*A/c)^2)*(((n : ℝ)*η)⁻¹)^2 := by
  let μ := gaussianFrom u s
  let q (i : Fin n) := (inversePole (fun j => symmetricFill u j j) w i)^2/(n : ℂ)
  let D (y : UpperEntries n) := ∑ i, q i*(gaussianDiagonalIncrement u y i : ℂ)
  let Z (y : UpperEntries n) := ∑ i, q i*gaussianSchurFluctuation y s i ∅ E η
  let B (y : UpperEntries n) := ∑ i, q i*gaussianSchurRankCorrection y s i E η
  let e (y : UpperEntries n) := ∑ i, q i*deformedDiagonalSchurError u y s i E η
  let C := ((n : ℝ)*η)⁻¹
  let cap := (2*A/c)*C
  have hC : 0 ≤ C := by unfold C; positivity
  have hcC : 0 ≤ cap := by unfold cap; positivity
  have hM (i : Fin n) : MemLp (fun y => (gaussianDiagonalIncrement u y i : ℂ)) 2 μ :=
    ((memLp_gaussianFrom_coordinate u s (rowUpperIndex i i) (by norm_num)).sub
      (memLp_const (symmetricFill u i i))).ofReal
  have hId : Integrable (fun y => ‖D y‖^2) μ :=
    (memLp_finsetSum _ fun i _ => (hM i).const_mul (q i)).integrable_norm_pow'
  have hIz : Integrable (fun y => ‖Z y‖^2) μ :=
    (memLp_finsetSum _ fun i _ => (memLp_gaussianSchurFluctuation u s i ∅ E η hη).const_mul
      (q i)).integrable_norm_pow'
  have hD : (∫ y, ‖D y‖^2 ∂μ) ≤ (2*A/c)*C^2 :=
    integral_norm_sq_gaussianDiagonalPoleAverage_le hn u hs hη hηw hc hcw hA hwTrace
  have hZ : (∫ y, ‖Z y‖^2 ∂μ) ≤ 2*A*(A+R+3+A)/c^2*C^2 := by
    have h := integral_norm_sq_gaussianSchurPoleAverage_le_of_trace_near hn u hu hs E η hη
      hNη w m hηw hc hcw hA hR hwTrace hm hbad hp hTrace
    exact h.trans_eq (by unfold C; ring)
  have hB (y : UpperEntries n) : ‖B y‖ ≤ cap :=
    norm_gaussianSchurRankPoleAverage_le hn u y hs E η hη (hη.trans_le hηw) hc hcw hA hwTrace
  have hSplit (y : UpperEntries n) : e y = D y-Z y+B y := by
    simp only [e,D,Z,B,deformedDiagonalSchurError_eq_fluctuation u y s _ E η hη.ne',
      gaussianDiagonalIncrement,gaussianSchurRankCorrection,mul_add,mul_sub,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
  change (∫ y, ‖e y‖^2 ∂μ) ≤ _
  calc
    _ ≤ ∫ y, 3*(‖D y‖^2+‖Z y‖^2+cap^2) ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (((hId.add hIz).add (integrable_const _)).const_mul _) (Filter.Eventually.of_forall ?_)
      intro y
      change ‖e y‖^2 ≤ 3*(‖D y‖^2+‖Z y‖^2+cap^2)
      rw [hSplit]
      exact (norm_sq_sub_add_le _ _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hB y) 2)) (by norm_num))
    _ = 3*((∫ y, ‖D y‖^2 ∂μ)+(∫ y, ‖Z y‖^2 ∂μ)+cap^2) := by
      have hDz : Integrable (fun y => ‖D y‖^2+‖Z y‖^2) μ := hId.add hIz
      rw [integral_const_mul,integral_add hDz (integrable_const (cap^2)),integral_add hId hIz]
      simp
    _ ≤ 3*((2*A/c)*C^2+2*A*(A+R+3+A)/c^2*C^2+cap^2) := by gcongr
    _ = _ := by unfold cap C; ring

end LevyProbe
