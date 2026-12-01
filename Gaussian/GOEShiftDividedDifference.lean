module

public import Gaussian.ShiftMesoscopicVariance
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Divided differences and the derivative used in the semicircle variance integral. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace LevyProbe

/-- The first divided difference with its continuous value on the diagonal. -/
def spectralDividedDifference (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if y = x then deriv f x else (f y - f x) / (y - x)

theorem measurable_spectralDividedDifference {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Measurable (fun p : ℝ × ℝ => spectralDividedDifference f p.1 p.2) := by
  have hf' := hf.continuous_deriv_one
  unfold spectralDividedDifference
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst)
    (hf'.measurable.comp measurable_fst) ?_
  exact ((hf.continuous.measurable.comp measurable_snd).sub
    (hf.continuous.measurable.comp measurable_fst)).div (measurable_snd.sub measurable_fst)

/-- The difference quotient extends continuously in the second energy. -/
theorem continuous_spectralDividedDifference_right {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (x : ℝ) : Continuous (spectralDividedDifference f x) := by
  apply continuous_iff_continuousAt.2
  intro y
  by_cases hy : y = x
  · subst y
    apply continuousAt_iff_punctured_nhds.mpr
    have h := (hasDerivAt_iff_tendsto_slope).mp ((hf.differentiable (by norm_num) x).hasDerivAt)
    rw [show spectralDividedDifference f x x = deriv f x by simp [spectralDividedDifference]]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hux : u ≠ x := hu
    simp [spectralDividedDifference, hux, slope_def_field]
  · have hc : ContinuousAt (fun t => (f t - f x) / (t-x)) y :=
      (hf.continuous.continuousAt.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hy)
    apply hc.congr_of_eventuallyEq
    have hAway : ∀ᶠ t in 𝓝 y, t ∈ ({x}ᶜ : Set ℝ) :=
      isOpen_compl_singleton.mem_nhds hy
    filter_upwards [hAway] with t ht
    have htx : t ≠ x := ht
    simp [spectralDividedDifference, htx]

theorem abs_spectralDividedDifference_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hC : ∀ x, |deriv f x| ≤ C) (x y : ℝ) :
    |spectralDividedDifference f x y| ≤ C := by
  by_cases hy : y = x
  · simpa only [spectralDividedDifference, hy, if_true] using hC x
  let C₀ : NNReal := ⟨C, (abs_nonneg _).trans (hC 0)⟩
  have hLip : LipschitzWith C₀ f := lipschitzWith_of_nnNorm_deriv_le
    (hf.differentiable (by norm_num)) (fun z => by
      exact_mod_cast (show ‖deriv f z‖ ≤ C from by simpa only [Real.norm_eq_abs] using hC z))
  rw [spectralDividedDifference, if_neg hy, abs_div]
  apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hy))).2
  have h := hLip.dist_le_mul y x
  change dist (f y) (f x) ≤ C * dist y x at h
  simpa only [Real.dist_eq] using h

/-- The scalar factor whose derivative converts the variance into its
quadratic difference-quotient form. -/
def spectralSquaredDifferenceOverGap (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (f y - f x)^2 / (y-x)

theorem spectralSquaredDifferenceOverGap_eq_gap_mul_dividedDifference_sq
    (f : ℝ → ℝ) (x y : ℝ) :
    spectralSquaredDifferenceOverGap f x y = (y-x) * spectralDividedDifference f x y ^ 2 := by
  by_cases hy : y = x
  · simp [spectralSquaredDifferenceOverGap, hy]
  · simp only [spectralSquaredDifferenceOverGap, spectralDividedDifference, if_neg hy]
    field_simp [sub_ne_zero.mpr hy]

/-- The derivative of the squared difference over the gap, including at
the former singularity \(y=x\). -/
theorem hasDerivAt_spectralSquaredDifferenceOverGap {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (spectralSquaredDifferenceOverGap f x)
      (2 * deriv f y * spectralDividedDifference f x y - spectralDividedDifference f x y ^ 2) y := by
  by_cases hy : y = x
  · subst y
    have hCoeff : 2 * deriv f x * spectralDividedDifference f x x -
        spectralDividedDifference f x x ^ 2 = (deriv f x)^2 := by
      simp only [spectralDividedDifference, if_true]
      ring
    rw [hCoeff]
    apply hasDerivAt_iff_tendsto_slope.mpr
    have hc : ContinuousAt (fun y => spectralDividedDifference f x y ^ 2) x :=
      ((continuous_spectralDividedDifference_right hf x).pow 2).continuousAt
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
    rw [show spectralDividedDifference f x x = deriv f x by simp [spectralDividedDifference]] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y ≠ x := hy
    rw [slope_def_field, show spectralSquaredDifferenceOverGap f x x = 0 by
      simp [spectralSquaredDifferenceOverGap], sub_zero,
      spectralSquaredDifferenceOverGap_eq_gap_mul_dividedDifference_sq]
    simp [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
  · have hn : HasDerivAt (fun t => f t - f x) (deriv f y) y :=
      ((hf.differentiable (by norm_num) y).hasDerivAt).sub_const _
    have hd : HasDerivAt (fun t : ℝ => t - x) 1 y := (hasDerivAt_id y).sub_const x
    refine ((hn.pow 2).div hd (sub_ne_zero.mpr hy)).congr_deriv ?_
    simp only [spectralDividedDifference, if_neg hy, Pi.pow_apply, Pi.sub_apply, id_eq,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [sub_ne_zero.mpr hy]

theorem spectralDividedDifference_sq_eq_mesoscopicDifferenceQuotientSq {f : ℝ → ℝ}
    {x y : ℝ} (hy : y ≠ x) :
    spectralDividedDifference f x y ^ 2 = mesoscopicDifferenceQuotientSq f x y := by
  simp only [spectralDividedDifference, if_neg hy, mesoscopicDifferenceQuotientSq]
  field_simp [sub_ne_zero.mpr hy, sub_ne_zero.mpr hy.symm]
  ring

end LevyProbe
