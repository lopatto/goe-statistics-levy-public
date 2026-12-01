module

public import TauCeti.Probability.BrownianMotion.Filtered
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Integrable residuals for the sampled weighted Brownian energy. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace LevyProbe

/-- The residual budget of one weighted energy step in terms of its finite variation
integrals, their left endpoint slopes and the Brownian increment. -/
def shortRangeWeightedStepResidual (h da a db b r : ℝ) : ℝ :=
  |da-a*h| + h^2 + |db+b|^3 + h*|db+b| + |b-r*h| + |(db+b)^2-db^2|

theorem shortRangeWeightedStepResidual_nonneg {h : ℝ} (hh : 0 ≤ h) (da a db b r : ℝ) :
    0 ≤ shortRangeWeightedStepResidual h da a db b r := by
  unfold shortRangeWeightedStepResidual
  positivity

/-- A Brownian increment with an added bounded variation term has all finite moments. -/
theorem memLp_shortRange_boundedDriftIncrement {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t)
    (σ : ℝ) (A : Ω → ℝ) {K : ℝ} (hA : AEMeasurable A P)
    (hA₀ : ∀ᵐ ω ∂P, |A ω| ≤ K) (p : ℕ) :
    MemLp (fun ω => σ*(B t ω - B s ω) + A ω) p P := by
  let _ : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hD : MemLp (fun ω => B t ω - B s ω) p P :=
    (hB.hasLaw_sub_of_le hst).memLp (memLp_id_gaussianReal' (p : ENNReal) (by simp))
  have hALp : MemLp A p P := MemLp.of_bound hA.aestronglyMeasurable K
    (by simpa only [Real.norm_eq_abs] using hA₀)
  exact (hD.const_mul σ).add hALp

/-- The unweighted residual bound is integrable for every bounded-drift Brownian step. -/
theorem integrable_shortRangeWeightedStepResidual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t)
    (σ h : ℝ) (V a A r : Ω → ℝ) {K : ℝ} (hV : Integrable V P)
    (ha : Integrable a P) (hr : Integrable r P) (hA : AEMeasurable A P)
    (hA₀ : ∀ᵐ ω ∂P, |A ω| ≤ K) :
    Integrable (fun ω => shortRangeWeightedStepResidual h (V ω) (a ω)
      (σ*(B t ω-B s ω)) (A ω) (r ω)) P := by
  let _ : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let D (ω : Ω) := σ*(B t ω-B s ω)
  let Y (ω : Ω) := D ω + A ω
  have hY₂ : MemLp Y 2 P := memLp_shortRange_boundedDriftIncrement hB hst σ A hA hA₀ 2
  have hY₃ : MemLp Y 3 P := memLp_shortRange_boundedDriftIncrement hB hst σ A hA hA₀ 3
  have hAInt : Integrable A P := Integrable.of_bound hA.aestronglyMeasurable K
    (by simpa only [Real.norm_eq_abs] using hA₀)
  have hD₂ : Integrable (fun ω => (D ω)^2) P := by
    simpa only [D,mul_pow] using (hB.integrable_pow_sub s t 2).const_mul (σ^2)
  have h₁ : Integrable (fun ω => |V ω-a ω*h|) P := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hV.sub (ha.mul_const h)).norm
  have h₃ : Integrable (fun ω => |Y ω|^3) P := by
    simpa only [Real.norm_eq_abs] using hY₃.integrable_norm_pow (by decide)
  have h₄ : Integrable (fun ω => h*|Y ω|) P := by
    simpa only [Real.norm_eq_abs] using (hY₂.integrable (by norm_num)).norm.const_mul h
  have h₅ : Integrable (fun ω => |A ω-r ω*h|) P := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hAInt.sub (hr.mul_const h)).norm
  have h₆ : Integrable (fun ω => |(Y ω)^2-(D ω)^2|) P := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hY₂.integrable_sq.sub hD₂).norm
  exact (((((h₁.add (integrable_const (h^2))).add h₃).add h₄).add h₅).add h₆)

end LevyProbe
