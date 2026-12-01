module

public import Gaussian.ShiftHelfferScalar
public import Gaussian.ShiftHelfferBoundary
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The real-axis boundary and lower-height cutoff limits. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace LevyProbe

private theorem helfferScalarResolvent_re (a x y : ℝ) :
    (helfferScalarResolvent a x y).re = (a - x) / ((a - x)^2 + y^2) := by
  simp only [helfferScalarResolvent, Complex.inv_re, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, zero_sub, sub_zero, mul_one, add_zero]
  ring

private theorem helfferScalarResolvent_im (a x y : ℝ) :
    (helfferScalarResolvent a x y).im = y / ((a - x)^2 + y^2) := by
  simp only [helfferScalarResolvent, Complex.inv_im, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, zero_sub, sub_zero, mul_one, add_zero]
  ring

private theorem helffer_boundary_im {f χ : ℝ → ℝ} (a x : ℝ) {y : ℝ} (hy : 0 < y) :
    (helfferAlmostAnalytic f χ x y * helfferScalarResolvent a x y).im =
      χ y * (Real.pi * (poissonKernel y (a - x) * f x) +
        (y * (a - x) / ((a - x)^2 + y^2)) * deriv f x) := by
  rw [Complex.mul_im, helfferScalarResolvent_re, helfferScalarResolvent_im]
  simp only [helfferAlmostAnalytic, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_zero, zero_sub, mul_one, add_zero]
  unfold poissonKernel
  have hd : (a - x)^2 + y^2 ≠ 0 := by positivity
  field_simp [Real.pi_pos.ne', hd]
  ring

/-- The imaginary boundary integral of the almost-analytic extension times
the scalar resolvent tends to \(\pi f(a)\) from positive heights. -/
theorem tendsto_integral_helfferAlmostAnalytic_boundary {f χ : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) {e : ℝ} (he : 0 < e)
    (hχ : ∀ y ∈ Ioo (-e) e, χ y = 1) (a : ℝ) :
    Tendsto (fun y : ℝ =>
      ∫ x, (helfferAlmostAnalytic f χ x y * helfferScalarResolvent a x y).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * f a)) := by
  have hf' : Continuous (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) f from hf)).2.2.continuous
  obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuous hf.continuous
  have hP := (tendsto_integral_poissonKernel_mul hf.continuous hC a).const_mul Real.pi
  have hQ := (tendsto_integral_regularized_conjugateKernel_mul hf'.measurable
    (hf'.integrable_of_hasCompactSupport hfs.deriv) a).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [← add_zero (Real.pi * f a)]
  refine (hP.add hQ).congr' ?_
  have hsmall : Iio e ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)
  filter_upwards [self_mem_nhdsWithin, hsmall] with y hy hye
  have hy₀ : 0 < y := hy
  have hye₀ : y < e := hye
  have hχy : χ y = 1 := hχ y ⟨by linarith only [hy₀,he], hye₀⟩
  let P (x : ℝ) := poissonKernel y (a - x)
  let Q (x : ℝ) := y * (a - x) / ((a - x)^2 + y^2)
  have hd (x : ℝ) : (a - x)^2 + y^2 ≠ 0 := by positivity
  have hPc : Continuous P := by
    unfold P poissonKernel
    exact continuous_const.div (by fun_prop) (fun x => mul_ne_zero Real.pi_pos.ne' (hd x))
  have hQc : Continuous Q := by
    unfold Q
    exact (by fun_prop : Continuous (fun x : ℝ => y * (a - x))).div (by fun_prop) hd
  have hPI : Integrable (fun x => P x * f x) :=
    (hPc.mul hf.continuous).integrable_of_hasCompactSupport hfs.mul_left
  have hQI : Integrable (fun x => Q x * deriv f x) :=
    (hQc.mul hf').integrable_of_hasCompactSupport hfs.deriv.mul_left
  change Real.pi * (∫ x, P x * f x) + (∫ x, Q x * deriv f x) = _
  rw [← integral_const_mul, ← integral_add (hPI.const_mul _) hQI]
  apply integral_congr_ae
  filter_upwards with x
  rw [helffer_boundary_im a x hy₀, hχy, one_mul]

/-- Removing the positive lower-height cutoff converges to integration over
the open upper half of the rectangle. -/
theorem tendsto_integral_prod_above_zero {g : ℝ × ℝ → ℝ} (hg : Integrable g) (l r H : ℝ) :
    Tendsto (fun y : ℝ => ∫ p in Icc l r ×ˢ Icc y H, g p) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p in Icc l r ×ˢ Ioc 0 H, g p)) := by
  let S (y : ℝ) := Icc l r ×ˢ Icc y H
  let S₀ := Icc l r ×ˢ Ioc (0 : ℝ) H
  have hS (y : ℝ) : MeasurableSet (S y) := measurableSet_Icc.prod measurableSet_Icc
  have hS₀ : MeasurableSet S₀ := measurableSet_Icc.prod measurableSet_Ioc
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[>] (0 : ℝ)) (μ := volume) (F := fun y => (S y).indicator g)
    (f := S₀.indicator g) (fun p => ‖g p‖)
    (Eventually.of_forall fun y => hg.aestronglyMeasurable.indicator (hS y))
    (Eventually.of_forall fun y => ae_of_all _ fun p => by
      rw [norm_indicator_eq_indicator_norm]
      exact indicator_le_self' (fun _ _ => norm_nonneg _) p)
    hg.norm
    (ae_of_all _ fun p => by
      refine tendsto_const_nhds.congr' ?_
      by_cases hp : p ∈ S₀
      · have hp₀ : 0 < p.2 := hp.2.1
        have hy : Iio p.2 ∈ 𝓝[>] (0 : ℝ) :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp₀)
        filter_upwards [hy] with y hy'
        have hp' : p ∈ S y := ⟨hp.1, ⟨le_of_lt hy', hp.2.2⟩⟩
        rw [indicator_of_mem hp, indicator_of_mem hp']
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have hy₀ : 0 < y := hy
        have hp' : p ∉ S y := fun h => hp ⟨h.1, ⟨hy₀.trans_le h.2.1, h.2.2⟩⟩
        rw [indicator_of_notMem hp, indicator_of_notMem hp'])
  simpa only [integral_indicator (hS _), integral_indicator hS₀, S, S₀] using hlim

end LevyProbe
