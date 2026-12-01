module

public import Limiting.AngularProfileConditionalExpectation
public import Limiting.StableRowAngularMoment
import Mathlib.MeasureTheory.Integral.Prod

/-! The frozen angular transform as a bounded Bochner-integrable weighted profile. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace LevyProbe

/-- The inverse of a damped stable row denominator is a right-half-plane coefficient. -/
def stableRowInverseCoefficient {ι : Type*} [Fintype ι] {z : ℂ} (hz : 0 < z.im)
    (A : ι → AngularHalfPlane) (x : ι → ℝ) : AngularHalfPlane :=
  ⟨(stableRowDenominator z (fun j => (A j : ℂ)) x)⁻¹, by
    rw [Complex.inv_re]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    exact hz.le.trans (im_le_stableRowDenominator_re z (fun j => (A j).property) x)⟩

theorem norm_stableRowInverseCoefficient_le {ι : Type*} [Fintype ι] {z : ℂ} (hz : 0 < z.im)
    (A : ι → AngularHalfPlane) (x : ι → ℝ) :
    ‖(stableRowInverseCoefficient hz A x : ℂ)‖ ≤ z.im⁻¹ := by
  let W := stableRowDenominator z (fun j => (A j : ℂ)) x
  have hRe : z.im ≤ W.re := im_le_stableRowDenominator_re z (fun j => (A j).property) x
  have hK : z.im ≤ ‖W‖ := hRe.trans (Complex.re_le_norm W)
  change ‖W⁻¹‖ ≤ _
  rw [norm_inv]
  exact (inv_le_inv₀ (hz.trans_le hK) hz).mpr hK

theorem continuous_stableRowInverseCoefficient {ι : Type*} [Fintype ι] {z : ℂ} (hz : 0 < z.im) :
    Continuous (fun a : (ι → AngularHalfPlane) × (ι → ℝ) => stableRowInverseCoefficient hz a.1 a.2) := by
  let W (a : (ι → AngularHalfPlane) × (ι → ℝ)) := stableRowDenominator z (fun j => (a.1 j : ℂ)) a.2
  have hW : Continuous W := by unfold W stableRowDenominator; fun_prop
  refine Continuous.subtype_mk (hW.inv₀ ?_) _
  intro a
  exact Complex.ne_zero_of_re_pos (hz.trans_le (im_le_stableRowDenominator_re z (fun j => (a.1 j).property) a.2))

/-- The row inverse profile before averaging the independent positive stable marks. -/
def stableMixtureInverseProfile {ι : Type*} [Fintype ι] {α r : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    (hr : 0 < r) (hs : 0 < r + α / 2 - 1) (σ : ℝ) (N : ℕ) {z : ℂ} (hz : 0 < z.im)
    (A : ι → AngularHalfPlane) (g l : ι → ℝ) : AngularProfilePair :=
  angularWeightedProfilePair (half_pos hα) (by linarith) hr hs
    (stableRowInverseCoefficient hz A (stableRowMixtureSample α σ N (l, g)))

theorem continuous_stableMixtureInverseProfile {ι : Type*} [Fintype ι] {α r : ℝ}
    (hα : 0 < α) (hα₂ : α < 2) (hr : 0 < r) (hs : 0 < r + α / 2 - 1)
    (σ : ℝ) (N : ℕ) {z : ℂ} (hz : 0 < z.im) :
    Continuous (fun v : ((ι → AngularHalfPlane) × (ι → ℝ)) × (ι → ℝ) =>
      stableMixtureInverseProfile hα hα₂ hr hs σ N hz v.1.1 v.1.2 v.2) := by
  have hc : Continuous (fun v : ((ι → AngularHalfPlane) × (ι → ℝ)) × (ι → ℝ) =>
      stableRowMixtureSample α σ N (v.2, v.1.2)) := by
    unfold stableRowMixtureSample stableGaussianSample
    apply continuous_pi
    intro j
    fun_prop
  have hA : Continuous (fun v : ((ι → AngularHalfPlane) × (ι → ℝ)) × (ι → ℝ) => v.1.1) :=
    continuous_fst.comp continuous_fst
  exact (continuous_angularWeightedProfilePair (half_pos hα) (by linarith) hr hs).comp
    ((continuous_stableRowInverseCoefficient hz).comp (hA.prodMk hc))

theorem norm_stableMixtureInverseProfile_le {ι : Type*} [Fintype ι] {α r : ℝ}
    (hα : 0 < α) (hα₂ : α < 2) (hr : 0 < r) (hs : 0 < r + α / 2 - 1)
    (σ : ℝ) (N : ℕ) {z : ℂ} (hz : 0 < z.im) (A : ι → AngularHalfPlane) (g l : ι → ℝ) :
    ‖stableMixtureInverseProfile hα hα₂ hr hs σ N hz A g l‖ ≤ 2 * z.im ^ (-α / 2) := by
  let W := stableRowInverseCoefficient hz A (stableRowMixtureSample α σ N (l, g))
  have h := norm_angularWeightedProfilePair_le (half_pos hα) (by linarith : α / 2 < 1) hr hs W
  have hPow := Real.rpow_le_rpow (norm_nonneg (W : ℂ)) (norm_stableRowInverseCoefficient_le hz A _) (half_pos hα).le
  rw [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, ← neg_div] at hPow
  exact h.trans (mul_le_mul (max_le (by norm_num) (by linarith)) hPow
    (Real.rpow_nonneg (norm_nonneg (W : ℂ)) _) (by norm_num))

theorem integrable_stableMixtureInverseProfile {ι : Type*} [Fintype ι] {α r : ℝ}
    (hα : 0 < α) (hα₂ : α < 2) (hr : 0 < r) (hs : 0 < r + α / 2 - 1)
    (σ : ℝ) (N : ℕ) {z : ℂ} (hz : 0 < z.im) (A : ι → AngularHalfPlane) (g : ι → ℝ) :
    Integrable (stableMixtureInverseProfile hα hα₂ hr hs σ N hz A g)
      (Measure.pi (fun _ => positiveStableMeasure (α / 2))) := by
  let : IsProbabilityMeasure (positiveStableMeasure (α / 2)) :=
    isProbabilityMeasure_positiveStableMeasure (half_pos hα) (by linarith)
  have hcPair : Continuous (fun l : ι → ℝ => ((A, g), l)) :=
    continuous_const.prodMk continuous_id
  have hcFull := @continuous_stableMixtureInverseProfile ι _ α r hα hα₂ hr hs σ N z hz
  have hc : Continuous (stableMixtureInverseProfile hα hα₂ hr hs σ N hz A g) := by
    have h := hcFull.comp hcPair
    change Continuous (stableMixtureInverseProfile hα hα₂ hr hs σ N hz A g) at h
    exact h
  exact (integrable_const (2 * z.im ^ (-α / 2))).mono' hc.stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun l => norm_stableMixtureInverseProfile_le hα hα₂ hr hs σ N hz A g l)

/-- The frozen weighted transform after averaging out the positive stable marks. -/
def frozenStableUpsilonProfile {ι : Type*} [Fintype ι] {α r : ℝ}
    (hα : 0 < α) (hα₂ : α < 2) (hr : 0 < r) (hs : 0 < r + α / 2 - 1)
    (σ : ℝ) (N : ℕ) {z : ℂ} (hz : 0 < z.im) (A : ι → AngularHalfPlane) (g : ι → ℝ) :
    AngularProfilePair :=
  (Real.Gamma (1 - α / 2) : ℂ) •
    ∫ l, stableMixtureInverseProfile hα hα₂ hr hs σ N hz A g l
      ∂Measure.pi (fun _ => positiveStableMeasure (α / 2))

theorem norm_frozenStableUpsilonProfile_le {ι : Type*} [Fintype ι] {α r : ℝ}
    (hα : 0 < α) (hα₂ : α < 2) (hr : 0 < r) (hs : 0 < r + α / 2 - 1)
    (σ : ℝ) (N : ℕ) {z : ℂ} (hz : 0 < z.im) (A : ι → AngularHalfPlane) (g : ι → ℝ) :
    ‖frozenStableUpsilonProfile hα hα₂ hr hs σ N hz A g‖ ≤
      Real.Gamma (1 - α / 2) * (2 * z.im ^ (-α / 2)) := by
  let : IsProbabilityMeasure (positiveStableMeasure (α / 2)) :=
    isProbabilityMeasure_positiveStableMeasure (half_pos hα) (by linarith)
  have hΓ : 0 ≤ Real.Gamma (1 - α / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  unfold frozenStableUpsilonProfile
  rw [norm_smul, Complex.norm_of_nonneg hΓ]
  apply mul_le_mul_of_nonneg_left _ hΓ
  simpa using norm_integral_le_of_norm_le_const
    (μ := Measure.pi fun _ : ι => positiveStableMeasure (α / 2))
    (ae_of_all _ fun l => norm_stableMixtureInverseProfile_le hα hα₂ hr hs σ N hz A g l)

/-- Measurable frozen coefficients and Gaussian marks give a Bochner-integrable transform. -/
theorem integrable_frozenStableUpsilonProfile {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {α r : ℝ}
    (hα : 0 < α) (hα₂ : α < 2) (hr : 0 < r) (hs : 0 < r + α / 2 - 1)
    (σ : ℝ) (N : ℕ) {z : ℂ} (hz : 0 < z.im) {A : Ω → ι → AngularHalfPlane} {g : Ω → ι → ℝ}
    (hA : Measurable A) (hg : Measurable g) :
    Integrable (fun x => frozenStableUpsilonProfile hα hα₂ hr hs σ N hz (A x) (g x)) μ := by
  let : IsProbabilityMeasure (positiveStableMeasure (α / 2)) :=
    isProbabilityMeasure_positiveStableMeasure (half_pos hα) (by linarith)
  have hC := continuous_stableMixtureInverseProfile (ι := ι) hα hα₂ hr hs σ N hz
  have hM := hC.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : ι => positiveStableMeasure (α / 2))
  have hS := hM.comp_measurable (hA.prodMk hg)
  have hSM : StronglyMeasurable (fun x => frozenStableUpsilonProfile hα hα₂ hr hs σ N hz (A x) (g x)) := by
    change StronglyMeasurable ((Real.Gamma (1 - α / 2) : ℂ) • ((fun a =>
      ∫ l, stableMixtureInverseProfile hα hα₂ hr hs σ N hz a.1 a.2 l
        ∂Measure.pi (fun _ => positiveStableMeasure (α / 2))) ∘ fun x => (A x, g x)))
    exact hS.const_smul (Real.Gamma (1 - α / 2) : ℂ)
  exact (integrable_const (Real.Gamma (1 - α / 2) * (2 * z.im ^ (-α / 2)))).mono'
    hSM.aestronglyMeasurable
    (ae_of_all _ fun x => norm_frozenStableUpsilonProfile_le hα hα₂ hr hs σ N hz (A x) (g x))

/-- The value of the weighted frozen transform is the exact integral defining Υ. -/
theorem frozenStableUpsilonProfile_value_eq_angularUpsilonTransform {ι : Type*} [Fintype ι]
    {α σ r : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ)
    (hr : 0 < r) (hs : 0 < r + α / 2 - 1) {N : ℕ} (hN : 0 < N)
    {z : ℂ} (hz : 0 < z.im) (A : ι → AngularHalfPlane)
    (hA : ∀ j, (A j : ℂ) = 0 ∨ 0 < (A j : ℂ).re) (g : ι → ℝ) (x : AngularSegment) :
    angularProfileValueEval x (frozenStableUpsilonProfile hα hα₂ hr hs σ N hz A g) =
      angularUpsilonTransform (α / 2) z
        (fun v => stableRowGaussianArgument α σ N (fun j => angularPairing (A j : ℂ) v) g)
        (normalizedAngularDirection (x : ℝ)) := by
  unfold frozenStableUpsilonProfile
  rw [map_smul, angularProfileValueEval_integral
    (integrable_stableMixtureInverseProfile hα hα₂ hr hs σ N hz A g)]
  exact integral_inverseAngle_frozenStableMixture_eq_angularUpsilonTransform hα hα₂ hσ hN hz _ hA g
    x.property.1 (sub_nonneg.mpr x.property.2) (by change 0 < (x : ℝ) + (1 - (x : ℝ)); linarith)

/-- Every frozen output belongs to the weighted reconstruction graph. -/
theorem frozenStableUpsilonProfile_mem_graph {ι : Type*} [Fintype ι] {α r : ℝ}
    (hα : 0 < α) (hα₂ : α < 2) (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < r + α / 2 - 1)
    (σ : ℝ) (N : ℕ) {z : ℂ} (hz : 0 < z.im) (A : ι → AngularHalfPlane) (g : ι → ℝ) :
    frozenStableUpsilonProfile hα hα₂ hr hs σ N hz A g ∈ angularWeightedGraphSpace hr₁ := by
  unfold frozenStableUpsilonProfile
  apply Submodule.smul_mem
  apply integral_mem_angularWeightedGraphSpace (integrable_stableMixtureInverseProfile hα hα₂ hr hs σ N hz A g) hr₁
  exact ae_of_all _ fun _ => angularWeightedProfilePair_mem_graph (half_pos hα) (by linarith) hr hr₁ hs _

/-- The exact frozen stable-row identity in both components of the weighted Banach profile. -/
theorem integral_weightedInverseProfile_scaledStableRow_eq_frozenUpsilonProfile {ι : Type*} [Fintype ι]
    {α σ r : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) (hr : 0 < r) (hs : 0 < r + α / 2 - 1)
    {μ : Measure ℝ} (hμ : IsStableLaw α σ μ) (N : ℕ) {z : ℂ} (hz : 0 < z.im)
    (A : ι → AngularHalfPlane) :
    (Real.Gamma (1 - α / 2) : ℂ) •
      (∫ x : ι → ℝ, angularWeightedProfilePair (half_pos hα) (by linarith) hr hs
        (stableRowInverseCoefficient hz A x) ∂Measure.pi (fun _ => scaledStableMarginal α N μ)) =
      ∫ g : ι → ℝ, frozenStableUpsilonProfile hα hα₂ hr hs σ N hz A g
        ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  let β := α / 2
  let L := Measure.pi (fun _ : ι => positiveStableMeasure β)
  let G := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let R := Measure.pi (fun _ : ι => scaledStableMarginal α N μ)
  let Q (x : ι → ℝ) := angularWeightedProfilePair (half_pos hα) (by linarith) hr hs
    (stableRowInverseCoefficient hz A x)
  let P := stableRowMixtureSample (ι := ι) α σ N
  let : IsProbabilityMeasure (positiveStableMeasure β) :=
    isProbabilityMeasure_positiveStableMeasure (half_pos hα) (by dsimp [β]; linarith)
  let : IsProbabilityMeasure L := inferInstance
  let : IsProbabilityMeasure G := inferInstance
  have hQC : Continuous Q :=
    (continuous_angularWeightedProfilePair (half_pos hα) (by linarith) hr hs).comp
      ((continuous_stableRowInverseCoefficient hz).comp (continuous_const.prodMk continuous_id))
  have hP : MeasurePreserving P (L.prod G) R :=
    measurePreserving_stableRowMixtureSample hα hα₂ hσ hμ N
  have hQI : Integrable (Q ∘ P) (L.prod G) := by
    refine (integrable_const (2 * z.im ^ (-α / 2))).mono'
      (hQC.stronglyMeasurable.comp_measurable hP.measurable).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => norm_stableMixtureInverseProfile_le hα hα₂ hr hs σ N hz A x.2 x.1
  change (Real.Gamma (1 - α / 2) : ℂ) • (∫ x, Q x ∂R) = _
  rw [← hP.map_eq, integral_map hP.measurable.aemeasurable hQC.stronglyMeasurable.aestronglyMeasurable]
  change _ • (∫ x, (Q ∘ P) x ∂L.prod G) = _
  rw [integral_prod_symm _ hQI]
  exact (integral_smul (μ := G) (Real.Gamma (1 - α / 2) : ℂ) (fun g => ∫ l, Q (P (l, g)) ∂L)).symm

end LevyProbe
