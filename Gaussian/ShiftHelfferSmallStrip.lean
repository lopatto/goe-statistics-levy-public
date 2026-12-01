module

public import Gaussian.ShiftHelfferIntegrable

/-! The real-axis strip error in the Helffer–Sjöstrand step. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- A bound on height times a resolvent remainder controls the contribution
of a variable-height strip. The width is allowed to depend on the energy. -/
theorem norm_integral_helfferDbarTwice_mul_smallStrip_le
    {f χ K δ : ℝ → ℝ} {R : ℝ × ℝ → ℂ} {e : ℝ}
    (hK : Measurable K) (hK₀ : ∀ x, 0 ≤ K x)
    (hf : ContDiff ℝ 2 f) (hδ : Measurable δ)
    (hδ₀ : ∀ x, 0 ≤ δ x) (hδe : ∀ x, δ x < e)
    (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (hL : Integrable (fun x => |deriv (deriv f) x| * K x))
    (hBound : ∀ p : ℝ × ℝ, |p.2| ≤ δ p.1 → ‖(p.2 : ℂ) * R p‖ ≤ K p.1) :
    let S : Set (ℝ × ℝ) := {p | |p.2| ≤ δ p.1}
    ‖∫ p in S, helfferDbarTwice f χ p.1 p.2 * R p‖ ≤
      2 * ∫ x, δ x * (|deriv (deriv f) x| * K x) := by
  intro S
  let L (x : ℝ) := |deriv (deriv f) x| * K x
  let B := S.indicator (fun p : ℝ × ℝ => L p.1)
  let J := (Icc (-e) e).indicator (fun _ => (1 : ℝ))
  have hS : MeasurableSet S := measurableSet_le (continuous_abs.measurable.comp measurable_snd) (hδ.comp measurable_fst)
  have hL₀ (x : ℝ) : 0 ≤ L x := mul_nonneg (abs_nonneg _) (hK₀ x)
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hf'' : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) (deriv f) from hf')).2.2.continuous
  have hLm : Measurable L := ((continuous_abs.comp hf'').measurable).mul hK
  have hJ : Integrable J :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have hBI : Integrable B := by
    have hdom : Integrable (fun p : ℝ × ℝ => L p.1 * J p.2) := by
      rw [Measure.volume_eq_prod]
      exact hL.mul_prod hJ
    refine hdom.mono' ((hLm.comp measurable_fst).indicator hS).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    change ‖S.indicator (fun q : ℝ × ℝ => L q.1) p‖ ≤ L p.1 * J p.2
    by_cases hp : p ∈ S
    · have hp' : p.2 ∈ Icc (-e) e := abs_le.mp ((show |p.2| ≤ δ p.1 from hp).trans (hδe p.1).le)
      simp [indicator_of_mem hp, J, indicator_of_mem hp', Real.norm_of_nonneg (hL₀ _)]
    · rw [indicator_of_notMem hp, norm_zero]
      exact mul_nonneg (hL₀ _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hnorm :
      ‖∫ p, S.indicator (fun q : ℝ × ℝ => helfferDbarTwice f χ q.1 q.2 * R q) p‖ ≤
        ∫ p, B p := by
    refine norm_integral_le_of_norm_le hBI (ae_of_all _ fun p => ?_)
    change ‖S.indicator _ p‖ ≤ S.indicator (fun q : ℝ × ℝ => L q.1) p
    by_cases hp : p ∈ S
    · have hp' : |p.2| < e := (show |p.2| ≤ δ p.1 from hp).trans_lt (hδe p.1)
      have hχp : χ p.2 = 1 := hflat _ (abs_lt.mp hp')
      have hχ'p : deriv χ p.2 = 0 := deriv_helfferCutoff_eq_zero hflat hp'
      simp only [indicator_of_mem hp, helfferDbarTwice, hχp, hχ'p, Complex.ofReal_one,
        Complex.ofReal_zero, mul_one, mul_zero, add_zero]
      calc
        _ = |deriv (deriv f) p.1| * ‖(p.2 : ℂ) * R p‖ := by
          simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hBound p hp) (abs_nonneg _)
    · simp [indicator_of_notMem hp]
  have hBval : (∫ p, B p) = 2 * ∫ x, δ x * L x := by
    rw [← integral_const_mul, Measure.volume_eq_prod, integral_prod _ (by
      simpa only [← Measure.volume_eq_prod] using hBI)]
    apply integral_congr_ae
    filter_upwards with x
    have heq : (fun y => B (x,y)) = (Icc (-(δ x)) (δ x)).indicator (fun _ => L x) := by
      funext y
      by_cases hy : |y| ≤ δ x
      · rw [show B (x,y) = L x from indicator_of_mem hy _, indicator_of_mem (abs_le.mp hy)]
      · rw [show B (x,y) = 0 from indicator_of_notMem hy _,
          indicator_of_notMem (fun hm => hy (abs_le.mpr hm))]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hδ₀ x]), smul_eq_mul]
    ring
  rw [integral_indicator hS, hBval] at hnorm
  exact hnorm

end LevyProbe
