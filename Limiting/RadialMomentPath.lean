module

public import Limiting.AngularRadialLayer
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Real-direction differentiation of the radial layer, including tangency to zero height. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

private theorem measurable_dampedMomentKernel_rate (β q : ℝ) (B A : ℂ) :
    Measurable (dampedMomentKernel β q B A) := by
  have h := (measurable_dampedMomentKernel β q).comp
    (show Measurable (fun t : ℝ => ((B, A), t)) from measurable_const.prodMk measurable_id)
  exact h

/-- Differentiating a real path of damping coefficients inserts the two radial moments. -/
theorem hasDerivAt_dampedMomentIntegral_path {β q a M u : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (ha : 0 < a) (hM : 0 ≤ M) {S : Set ℝ} (hS : S ∈ 𝓝 u)
    {B A dB dA : ℝ → ℂ}
    (hB : ∀ v ∈ S, 0 ≤ (B v).re) (hA : ∀ v ∈ S, a ≤ (A v).re)
    (hBD : ∀ v ∈ S, HasDerivAt B (dB v) v) (hAD : ∀ v ∈ S, HasDerivAt A (dA v) v)
    (hBd : ∀ v ∈ S, ‖dB v‖ ≤ M) (hAd : ∀ v ∈ S, ‖dA v‖ ≤ M) :
    HasDerivAt (fun v => dampedMomentIntegral β q (B v) (A v))
      (-(dB u) * dampedMomentIntegral β (q + 1) (B u) (A u) -
        dA u * dampedMomentIntegral β (q + β) (B u) (A u)) u := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (v : ℝ) := dampedMomentKernel β q (B v) (A v)
  let D (v t : ℝ) := -(dB v) * dampedMomentKernel β (q + 1) (B v) (A v) t -
    dA v * dampedMomentKernel β (q + β) (B v) (A v) t
  let bnd (s t : ℝ) := t ^ (s - 1) * Real.exp (-(a * t ^ β))
  let bound (t : ℝ) := M * (bnd (q + 1) t + bnd (q + β) t)
  have hu : u ∈ S := mem_of_mem_nhds hS
  have hBase (s : ℝ) (hs : 0 < s) : Integrable (bnd s) μ := by
    simpa only [bnd, μ, IntegrableOn, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := s - 1) (by linarith) hβ ha)
  have hI : Integrable bound μ := ((hBase (q + 1) (by linarith)).add
    (hBase (q + β) (by positivity))).const_mul _
  have hFInt (s : ℝ) (hs : 0 < s) : Integrable (dampedMomentKernel β s (B u) (A u)) μ :=
    integrableOn_dampedMomentKernel hβ hs (hB u hu) (ha.le.trans (hA u hu)) (Or.inr (ha.trans_le (hA u hu)))
  have hM₁ (v : ℝ) : Measurable (F v) := measurable_dampedMomentKernel_rate β q (B v) (A v)
  have hM₂ : Measurable (D u) := ((measurable_dampedMomentKernel_rate β (q + 1) (B u) (A u)).const_mul _).sub
    ((measurable_dampedMomentKernel_rate β (q + β) (B u) (A u)).const_mul _)
  have hNorm (t : ℝ) (ht : 0 < t) (v : ℝ) (hv : v ∈ S) (s : ℝ) :
      ‖dampedMomentKernel β s (B v) (A v) t‖ ≤ bnd s t := by
    rw [norm_dampedMomentKernel ht.le]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ht.le (hB v hv), mul_le_mul_of_nonneg_left (hA v hv) (Real.rpow_nonneg ht.le β)]
  have hBound : ∀ᵐ t ∂μ, ∀ v ∈ S, ‖D v t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v hv
    have ht' : 0 < t := ht
    unfold D bound
    calc
      _ ≤ ‖-(dB v) * dampedMomentKernel β (q + 1) (B v) (A v) t‖ +
          ‖dA v * dampedMomentKernel β (q + β) (B v) (A v) t‖ := norm_sub_le _ _
      _ ≤ M * bnd (q + 1) t + M * bnd (q + β) t := by
        simp only [norm_mul, norm_neg]
        exact add_le_add
          (mul_le_mul (hBd v hv) (hNorm t ht' v hv _) (norm_nonneg _) hM)
          (mul_le_mul (hAd v hv) (hNorm t ht' v hv _) (norm_nonneg _) hM)
      _ = _ := by ring
  have hDer : ∀ᵐ t ∂μ, ∀ v ∈ S, HasDerivAt (fun v => F v t) (D v t) v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v hv
    have ht' : 0 < t := ht
    let c : ℂ := -(t : ℂ)
    let d : ℂ := (t ^ β : ℝ)
    let w : ℂ := (t ^ (q - 1) : ℝ)
    have h := ((((hBD v hv).const_mul c).sub ((hAD v hv).const_mul d)).cexp).const_mul w
    change HasDerivAt (fun v => w * Complex.exp (c * B v - d * A v)) (D v t) v
    refine h.congr_deriv ?_
    unfold D dampedMomentKernel
    rw [show q + 1 - 1 = (q - 1) + 1 by ring, show q + β - 1 = (q - 1) + β by ring,
      Real.rpow_add ht', Real.rpow_add ht', Real.rpow_one, Complex.ofReal_mul, Complex.ofReal_mul]
    unfold w d c
    simp only [Pi.sub_apply]
    ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := S) (F := F) (F' := D)
    (bound := bound) hS (Eventually.of_forall fun v => (hM₁ v).aestronglyMeasurable)
    (hFInt q hq) hM₂.aestronglyMeasurable hBound hI hDer
  have hI₁ := (hFInt (q + 1) (by positivity)).const_mul (-(dB u))
  have hI₂ := (hFInt (q + β) (by positivity)).const_mul (dA u)
  refine h.2.congr_deriv ?_
  unfold D dampedMomentIntegral
  rw [integral_sub hI₁ hI₂, integral_const_mul, integral_const_mul]

end LevyProbe
