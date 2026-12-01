module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Distributions.Stable.Basic
import Limiting.Sector
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Moments.ComplexMGF
import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.Support

/-! The nonnegative stable law in the Laplace representation in `psi`. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Real Topology

namespace LevyProbe

open TauCeti.Probability

def positiveStableScale (p : ℝ) : NNReal :=
  Real.toNNReal ((Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2)) ^ p⁻¹)

/-- `psi`: the positive stable law with Laplace exponent
`Γ(1 - p) q^p`. Its location in the `S₁` parameterization is zero. -/
def positiveStableMeasure (p : ℝ) : Measure ℝ :=
  stableMeasure p 1 (positiveStableScale p) ((positiveStableScale p : ℝ) *
    Real.tan (Real.pi * p / 2))

private theorem cos_sectorAngle_pos {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    0 < Real.cos (Real.pi * p / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private theorem positiveStableScale_coe {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    (positiveStableScale p : ℝ) =
      (Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2)) ^ p⁻¹ := by
  have hΓ : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  unfold positiveStableScale
  exact Real.coe_toNNReal _ (Real.rpow_nonneg (mul_nonneg hΓ.le (cos_sectorAngle_pos hp hp₁).le) _)

theorem isProbabilityMeasure_positiveStableMeasure {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    IsProbabilityMeasure (positiveStableMeasure p) := by
  unfold positiveStableMeasure
  exact isProbabilityMeasure_stableMeasure ⟨hp, by linarith⟩ (by simp) _ _

theorem positiveStableScale_pos {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    0 < positiveStableScale p := by
  have hΓ : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  apply NNReal.coe_pos.mp
  rw [positiveStableScale_coe hp hp₁]
  exact Real.rpow_pos_of_pos (mul_pos hΓ (cos_sectorAngle_pos hp hp₁)) _

theorem support_positiveStableMeasure {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    (positiveStableMeasure p).support = Ici 0 := by
  have hscale := positiveStableScale_pos hp hp₁
  rw [positiveStableMeasure, support_stableMeasure_one_of_lt_one ⟨hp, hp₁⟩ hscale,
    stableS1Location_of_ne_one hp₁.ne]
  simp

theorem ae_nonneg_positiveStableMeasure {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    ∀ᵐ x ∂positiveStableMeasure p, 0 ≤ x := by
  have h := (positiveStableMeasure p).support_mem_ae
  rw [support_positiveStableMeasure hp hp₁] at h
  exact h

/-- `psi`: the positive stable law's Laplace transform on the nonnegative real axis. -/
theorem integral_exp_neg_mul_positiveStableMeasure {p q : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hq : 0 ≤ q) :
    (∫ x : ℝ, Real.exp (-(q * x)) ∂positiveStableMeasure p) =
      Real.exp (-(Real.Gamma (1 - p) * q ^ p)) := by
  let c := Real.Gamma (1 - p)
  let d := Real.cos (Real.pi * p / 2)
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  have hd : 0 < d := cos_sectorAngle_pos hp hp₁
  have hm := mgf_id_stableMeasure_of_ne_one (α := p) (β := 1) (t := -q)
    ⟨hp, by linarith⟩ hp₁.ne (by simp) (positiveStableScale p)
    ((positiveStableScale p : ℝ) * Real.tan (Real.pi * p / 2)) (by simpa using hq)
  have hleft : (∫ x : ℝ, Real.exp (-(q * x)) ∂positiveStableMeasure p) =
      mgf id (positiveStableMeasure p) (-q) := by simp [mgf, neg_mul]
  rw [hleft, positiveStableMeasure, hm, stableS1Location_of_ne_one hp₁.ne]
  simp only [one_mul, sub_self, zero_mul, zero_sub, abs_neg, abs_of_nonneg hq]
  rw [positiveStableScale_coe hp hp₁]
  change Real.exp (-((((c * d) ^ p⁻¹) * q) ^ p / d)) = Real.exp (-(c * q ^ p))
  rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hc.le hd.le) _) hq,
    ← Real.rpow_mul (mul_nonneg hc.le hd.le), inv_mul_cancel₀ hp.ne', Real.rpow_one]
  congr 2
  field_simp [hd.ne']

/-- `psi`: the same Laplace transform on the closed right half-plane, with principal powers. -/
theorem integral_cexp_neg_mul_positiveStableMeasure {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {q : ℂ} (hq : 0 ≤ q.re) :
    (∫ x : ℝ, Complex.exp (-(q * (x : ℂ))) ∂positiveStableMeasure p) =
      Complex.exp (-(Real.Gamma (1 - p) : ℂ) * q ^ (p : ℂ)) := by
  let μ := positiveStableMeasure p
  let : IsProbabilityMeasure μ := isProbabilityMeasure_positiveStableMeasure hp hp₁
  let f (w : ℂ) := complexMGF id μ (-w)
  let g (w : ℂ) := Complex.exp (-(Real.Gamma (1 - p) : ℂ) * w ^ (p : ℂ))
  let U : Set ℂ := {w | 0 < w.re}
  let B : Set ℂ := {w | 0 ≤ w.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hExp : Iio (0 : ℝ) ⊆ integrableExpSet id μ := by
    intro t ht
    exact integrable_exp_mul_stableMeasure (β := 1) (by simp)
      (positiveStableScale p) _ (by simpa using (mem_Iio.mp ht).le)
  have hfa : AnalyticOnNhd ℂ f U := by
    intro w hw
    have ht : (-w).re ∈ interior (integrableExpSet id μ) := by
      apply interior_maximal hExp isOpen_Iio
      simpa using (neg_neg_of_pos (show 0 < w.re from hw))
    exact (analyticAt_complexMGF ht).comp analyticAt_id.neg
  have hga : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro w hw
    have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl hw)
    have hd : DifferentiableAt ℂ g w := by
      exact ((differentiableAt_id.cpow (differentiableAt_const _) hslit).const_mul _).cexp
    exact hd.differentiableWithinAt
  have hReal (t : ℝ) (ht : 0 < t) : f t = g t := by
    unfold f g
    rw [← Complex.ofReal_neg, complexMGF_ofReal, ← Complex.ofReal_cpow ht.le,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_inj]
    simpa only [mgf, id_eq, neg_mul] using
      integral_exp_neg_mul_positiveStableMeasure hp hp₁ ht.le
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), f w = g w := by
    have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    have hpos : ∀ᶠ t in 𝓝[≠] (1 : ℝ), 0 < t :=
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    exact hcast.frequently (hpos.mono (fun t ht => hReal t ht)).frequently
  have heq : EqOn f g U :=
    hfa.eqOn_of_preconnected_of_frequently_eq hga (convex_halfSpace_re_gt 0).isPreconnected
      (by simp [U]) hfreq
  have hfc : ContinuousOn f B := by
    unfold f complexMGF
    refine continuousOn_of_dominated (bound := fun _ => 1) (fun w _ => ?_)
      (fun w hw => ?_) (integrable_const _) ?_
    · have hm : Measurable (fun x : ℝ => Complex.exp (-w * (x : ℂ))) := by fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁] with x hx
      rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) hx
    · refine Eventually.of_forall fun x => Continuous.continuousOn ?_
      fun_prop
  have hgc : ContinuousOn g B := by
    intro w hw
    have hc := Complex.continuousAt_cpow_const_of_re_pos (Or.inl (show 0 ≤ w.re from hw))
      (show 0 < (p : ℂ).re by simpa using hp)
    exact ((continuousAt_const.mul hc).cexp).continuousWithinAt
  have hB : B ⊆ closure U := by
    have hU : U = (Ioi (0 : ℝ)) ×ℂ (univ : Set ℝ) := by
      ext w
      simp [U, Complex.mem_reProdIm]
    rw [hU, Complex.closure_reProdIm, closure_Ioi, closure_univ]
    intro w hw
    simp [Complex.mem_reProdIm]
    exact hw
  have hUB : U ⊆ B := fun w hw => show 0 ≤ w.re from (show 0 < w.re from hw).le
  have hy := heq.of_subset_closure hfc hgc hUB hB hq
  simpa [f, g, complexMGF, id_eq, neg_mul] using hy

end LevyProbe
