module

public import Gaussian.SchurFluctuationAveragingMoments
public import Gaussian.SchurFluctuationAveragingScales
public import Gaussian.SchurFluctuationAveragingTrace

/-! The sharp second-moment scale of the actual Gaussian Schur average along the
deterministic subordination characteristic. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- For `universalityperturbation2`, the actual Gaussian Schur errors have a
sharp weighted average at the scale of the imaginary characteristic height. -/
theorem integral_norm_sq_gaussianSchurPoleAverage_le {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s : ℝ} (hs : 0 ≤ s) (E η : ℝ) (hη : 0 < η) (w : ℂ) (hηw : η ≤ w.im)
    {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hTrace : (stieltjesVector (fun i => symmetricFill u i i) w).im ≤ A)
    (hMinor : ∀ i, (∫ y, (normalizedMinorResolventTrace y i E η).im ∂(gaussianFrom u s)) ≤ M) :
    (∫ y, ‖∑ i, ((inversePole (fun j => symmetricFill u j j) w i)^2/(n : ℂ)) *
      gaussianSchurFluctuation y s i ∅ E η‖^2 ∂(gaussianFrom u s)) ≤
        2*A*(M+A)*(s/((n : ℝ)*η*w.im))^2 := by
  let μ := gaussianFrom u s
  let X (i : Fin n) (y : UpperEntries n) := gaussianSchurFluctuation y s i ∅ E η
  let d (i : Fin n) := symmetricFill u i i
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN' : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  have hDiag (i : Fin n) : (∫ y, ‖X i y‖^2 ∂μ) ≤ 2*(s/(n : ℝ))^2*((n : ℝ)*M/η) := by
    have hScale (y : UpperEntries n) :
        (minorResolvent y i E η).trace.im/η =
          ((n : ℝ)/η)*(normalizedMinorResolventTrace y i E η).im := by
      rw [normalizedMinorResolventTrace,hN',Complex.div_ofReal_im]
      field_simp [hN.ne',hη.ne']
    unfold X μ
    rw [integral_norm_sq_gaussianSchurFluctuation_eq_minorWard u hu hs i E η hη]
    simp_rw [hScale]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left (hMinor i) (div_nonneg hN.le hη.le)).trans_eq (by ring)
  exact integral_norm_sq_weightedPoleAverage_le hn μ X
    (fun i => memLp_gaussianSchurFluctuation u s i ∅ E η hη) d hη hηw hA hM
    (by norm_num : (0 : ℝ) ≤ 2) hTrace hDiag
    (fun i j hij => norm_integral_star_mul_gaussianSchurFluctuation_le u hu hs i j hij E η hη)

/-- For `universalityperturbation2`, the weak trace event suffices for the
sharp microscopic mean-square bound on the Schur contribution. -/
theorem integral_norm_sq_gaussianSchurPoleAverage_le_of_trace_near {n : ℕ}
    (hn : 0 < n) (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s : ℝ} (hs : 0 ≤ s) (E η : ℝ) (hη : 0 < η) (hNη : 1 ≤ (n : ℝ)*η)
    (w m : ℂ) (hηw : η ≤ w.im) {c A R : ℝ} (hc : 0 < c) (hcw : c*s ≤ w.im)
    (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hwTrace : (stieltjesVector (fun i => symmetricFill u i i) w).im ≤ A)
    (hm : m.im ≤ A) {bad : Set (UpperEntries n)} (hbad : MeasurableSet bad)
    (hp : (gaussianFrom u s).real bad ≤ η)
    (hTrace : ∀ y ∉ bad, ‖traceResolvent y E η-m‖ ≤ R) :
    (∫ y, ‖∑ i, ((inversePole (fun j => symmetricFill u j j) w i)^2/(n : ℂ)) *
      gaussianSchurFluctuation y s i ∅ E η‖^2 ∂(gaussianFrom u s)) ≤
        2*A*(A+R+3+A)*((c*(n : ℝ)*η)⁻¹)^2 := by
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := by
    unfold μ
    rw [← map_gaussianFromStandardUpper]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_gaussianFromStandardUpper u s).aemeasurable).2 inferInstance
  have hMinor (i : Fin n) : (∫ y, (normalizedMinorResolventTrace y i E η).im ∂μ) ≤ A+R+3 :=
    integral_im_normalizedMinorResolventTrace_le_of_trace_near μ i E η hη hNη hbad hp hA hR hm hTrace
  have h := integral_norm_sq_gaussianSchurPoleAverage_le hn u hu hs E η hη w hηw hA
    (show 0 ≤ A+R+3 by positivity) hwTrace hMinor
  exact h.trans (mul_le_mul_of_nonneg_left
    (schurScale_le_microscopicScale (Nat.cast_pos.mpr hn) hη (hη.trans_le hηw) hs hc hcw)
    (by positivity))

end LevyProbe
