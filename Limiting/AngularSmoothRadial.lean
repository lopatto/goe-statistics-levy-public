module

public import Limiting.AngularPositiveRate
public import Limiting.AngularNormalizedOperator
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The radial operator on smooth angular profiles and its differentiated form. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace LevyProbe

theorem continuousOn_dampedMomentIntegral {β q a : ℝ} (hβ : 0 < β) (hq : 0 < q) (ha : 0 < a) :
    ContinuousOn (fun w : ℂ × ℂ => dampedMomentIntegral β q w.1 w.2)
      {w | 0 ≤ w.1.re ∧ a ≤ w.2.re} := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (w : ℂ × ℂ) := dampedMomentKernel β q w.1 w.2
  let B (t : ℝ) := t ^ (q - 1) * Real.exp (-(a * t ^ β))
  have hI : Integrable B μ := by
    simpa only [B, μ, IntegrableOn, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := q - 1) (by linarith) hβ ha)
  change ContinuousOn (fun w => ∫ t, F w t ∂μ) _
  refine continuousOn_of_dominated (fun w _ => ?_) (fun w hw => ?_) hI ?_
  · have h := (measurable_dampedMomentKernel β q).comp
      (show Measurable (fun t : ℝ => (w, t)) from measurable_const.prodMk measurable_id)
    exact h.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 ≤ t := (mem_Ioi.mp ht).le
    unfold F
    rw [norm_dampedMomentKernel ht₀]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht₀ _)
    apply Real.exp_le_exp.mpr
    have hw₁ := mul_nonneg ht₀ hw.1
    have hw₂ := mul_le_mul_of_nonneg_left hw.2 (Real.rpow_nonneg ht₀ β)
    linarith [mul_comm a (t ^ β)]
  · refine Eventually.of_forall fun t => Continuous.continuousOn ?_
    unfold F dampedMomentKernel
    fun_prop

/-- The affine spectral rate on the normalized angular segment. -/
def angularLinearRate (h : ℂ) (x : ℝ) : ℂ := angularPairing h (normalizedAngularDirection x)

theorem hasDerivAt_angularLinearRate (h : ℂ) (x : ℝ) :
    HasDerivAt (angularLinearRate h) (h - conj h) x := by
  have h₁ := ((hasDerivAt_id x).ofReal_comp).const_mul h
  have h₂ := (((hasDerivAt_id x).const_sub 1).ofReal_comp).const_mul (conj h)
  convert h₁.add h₂ using 1
  · funext y
    simp [angularLinearRate, angularPairing, normalizedAngularDirection, sub_eq_add_neg]
  · simp [sub_eq_add_neg]

/-- A globally smooth extension of the radial layer of a positive C¹ segment profile. -/
def angularSmoothRadial (β a : ℝ) (h : ℂ) (H : ℝ → ℂ) (x : ℝ) : ℂ :=
  angularRadialLayer β (angularPositiveRate a (H x)) (angularLinearRate h x)

def angularSmoothRadialDerivative (β a : ℝ) (h : ℂ) (H d : ℝ → ℂ) (x : ℝ) : ℂ :=
  let B := angularLinearRate h x
  let A := angularPositiveRate a (H x)
  (β : ℂ) * (-(h - conj h) * dampedMomentIntegral β (β + 1) B A -
    angularPositiveRateDerivative a (H x) (d x) * dampedMomentIntegral β (β + β) B A)

theorem hasDerivAt_angularSmoothRadial {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    {h : ℂ} (hh : 0 ≤ h.re) {H d : ℝ → ℂ} (hH : Continuous H) (hd : Continuous d)
    (hDer : ∀ x, HasDerivAt H (d x) x) (x : ℝ) :
    HasDerivAt (angularSmoothRadial β a h H) (angularSmoothRadialDerivative β a h H d x) x := by
  let A (v : ℝ) := angularPositiveRate a (H v)
  let B := angularLinearRate h
  let dA (v : ℝ) := angularPositiveRateDerivative a (H v) (d v)
  let dB : ℝ → ℂ := fun _ => h - conj h
  let M := max (‖dA x‖ + 1) ‖h - conj h‖
  let S := {v : ℝ | ‖dA v‖ < ‖dA x‖ + 1}
  have hdA : Continuous dA := continuous_angularPositiveRateDerivative hH hd
  have hS : S ∈ 𝓝 x := (isOpen_lt hdA.norm continuous_const).mem_nhds (by simp)
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_right _ _)
  have hb (v : ℝ) : 0 ≤ (B v).re := by
    unfold B angularLinearRate
    rwa [re_angularPairing_normalizedAngularDirection]
  have ha' (v : ℝ) : a / 2 ≤ (A v).re := by
    exact (show a / 2 ≤ 3 * a / 4 by linarith).trans (angularPositiveRate_re_le ha _)
  have hAD (v : ℝ) : HasDerivAt A (dA v) v := hasDerivAt_angularPositiveRate (hDer v)
  have hBD (v : ℝ) : HasDerivAt B (dB v) v := hasDerivAt_angularLinearRate h v
  have hD := hasDerivAt_dampedMomentIntegral_path hβ hβ (half_pos ha) hM hS
    (fun v _ => hb v) (fun v _ => ha' v) (fun v _ => hBD v) (fun v _ => hAD v)
    (fun _ _ => le_max_right _ _) (fun v (hv : ‖dA v‖ < ‖dA x‖ + 1) => hv.le.trans (le_max_left _ _))
  exact hD.const_mul _

theorem continuous_angularSmoothRadialDerivative {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    {h : ℂ} (hh : 0 ≤ h.re) {H d : ℝ → ℂ} (hH : Continuous H) (hd : Continuous d)
    (hDer : ∀ x, HasDerivAt H (d x) x) :
    Continuous (angularSmoothRadialDerivative β a h H d) := by
  let A (v : ℝ) := angularPositiveRate a (H v)
  let B := angularLinearRate h
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_angularPositiveRate (hDer x)).continuousAt
  have hB : Continuous B := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_angularLinearRate h x).continuousAt
  have hC (q : ℝ) (hq : 0 < q) : Continuous (fun x => dampedMomentIntegral β q (B x) (A x)) := by
    refine (continuousOn_dampedMomentIntegral hβ hq (half_pos ha)).comp_continuous (hB.prodMk hA) (fun x => ?_)
    refine ⟨?_, (show a / 2 ≤ 3 * a / 4 by linarith).trans (angularPositiveRate_re_le ha _)⟩
    unfold B angularLinearRate
    rwa [re_angularPairing_normalizedAngularDirection]
  have hD := continuous_angularPositiveRateDerivative (a := a) hH hd
  exact (((hC (β + 1) (by positivity)).const_mul (-(h - conj h))).sub
    (hD.mul (hC (β + β) (by positivity)))).const_mul _

end LevyProbe
