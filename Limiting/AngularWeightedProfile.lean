module

public import Limiting.AngularWeightedBasics
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The value and weighted derivative profiles as a continuous-map-valued random variable. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

/-- The closed right half-plane for the angular power. -/
abbrev AngularHalfPlane := {z : ℂ // 0 ≤ z.re}

/-- The segment parametrizing the first-quadrant directions. -/
abbrev AngularSegment := Icc (0 : ℝ) 1

/-- Ambient Banach space for a value profile and a weighted derivative profile. -/
abbrev AngularProfilePair := C(AngularSegment, ℂ) × C(AngularSegment, ℂ)

private theorem continuous_angularPairing_joint :
    Continuous (fun v : AngularHalfPlane × AngularSegment =>
      angularPairing (v.1 : ℂ) (normalizedAngularDirection (v.2 : ℝ))) := by
  simp_rw [angularPairing_normalizedAngularDirection]
  fun_prop

private theorem continuous_angularCenterWeight : Continuous angularCenterWeight := by
  unfold angularCenterWeight
  fun_prop

private theorem continuous_angularPowerProfile_joint {p : ℝ} (hp : 0 < p) :
    Continuous (fun v : AngularHalfPlane × AngularSegment =>
      angularPowerProfile p (v.1 : ℂ) (v.2 : ℝ)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  exact (Complex.continuousAt_cpow_const_of_re_pos
    (Or.inl (by simpa only [re_angularPairing_normalizedAngularDirection] using v.1.property))
    (by simpa using hp)).comp continuous_angularPairing_joint.continuousAt

theorem continuous_angularWeightedPowerDerivative_joint {p r : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r) (hs : 0 < r + p - 1) :
    Continuous (fun v : AngularHalfPlane × AngularSegment =>
      angularWeightedPowerDerivative p r (v.1 : ℂ) (v.2 : ℝ)) := by
  let L (v : AngularHalfPlane × AngularSegment) := angularPairing (v.1 : ℂ) (normalizedAngularDirection v.2)
  let q (v : AngularHalfPlane × AngularSegment) := angularCenterWeight (v.2 : ℝ)
  let D (v : AngularHalfPlane × AngularSegment) := angularWeightedPowerDerivative p r (v.1 : ℂ) (v.2 : ℝ)
  let B (v : AngularHalfPlane × AngularSegment) := (2 * p * ‖(v.1 : ℂ)‖ ^ p) * q v ^ (r + p - 1)
  have hq : Continuous q := continuous_angularCenterWeight.comp (continuous_subtype_val.comp continuous_snd)
  have hB : Continuous B := by
    unfold B
    apply Continuous.mul
    · exact continuous_const.mul ((Real.continuous_rpow_const hp.le).comp
        (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)))
    · exact (Real.continuous_rpow_const hs.le).comp hq
  have hD (v : AngularHalfPlane × AngularSegment) : ‖D v‖ ≤ B v :=
    norm_angularWeightedPowerDerivative_le hp hp₁ hr hs _ v.2.property
  change Continuous D
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : L v = 0
  · have hL := norm_angularPairing_normalizedAngularDirection_ge (v.1 : ℂ)
      (angularCenterWeight_le_one v.2.property)
    change ‖(v.1 : ℂ)‖ * q v ≤ ‖L v‖ at hL
    rw [hv, norm_zero] at hL
    have hZ : ‖(v.1 : ℂ)‖ * q v = 0 :=
      le_antisymm hL (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    have hB₀ : B v = 0 := by
      rcases mul_eq_zero.mp hZ with h | h
      · simp [B, h, Real.zero_rpow hp.ne']
      · simp [B, h, Real.zero_rpow hs.ne']
    have hD₀ : D v = 0 := norm_le_zero_iff.mp ((hD v).trans_eq hB₀)
    change Tendsto D (𝓝 v) (𝓝 (D v))
    rw [hD₀, tendsto_zero_iff_norm_tendsto_zero]
    have hLimit : Tendsto B (𝓝 v) (𝓝 (B v)) := hB.continuousAt
    rw [hB₀] at hLimit
    exact squeeze_zero (fun w => norm_nonneg (D w)) hD hLimit
  · have hSlit : L v ∈ Complex.slitPlane := slitPlane_of_re_nonneg_of_ne_zero
      (by simpa only [L, re_angularPairing_normalizedAngularDirection] using v.1.property) hv
    have hPower : ContinuousAt (fun w => L w ^ ((p - 1 : ℝ) : ℂ)) v :=
      (continuousAt_cpow_const hSlit).comp continuous_angularPairing_joint.continuousAt
    have hWeight : Continuous (fun w => ((q w ^ r : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hr.le).comp hq)
    have hCoeff : Continuous (fun w : AngularHalfPlane × AngularSegment =>
        ((2 * p * (w.1 : ℂ).im : ℝ) : ℂ) * Complex.I) := by fun_prop
    exact hWeight.continuousAt.mul (hCoeff.continuousAt.mul hPower)

/-- The principal-power profile as a pair of continuous functions, extending through the midpoint. -/
def angularWeightedProfilePair {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r)
    (hs : 0 < r + p - 1) (z : AngularHalfPlane) : AngularProfilePair :=
  (⟨fun x => angularPowerProfile p (z : ℂ) (x : ℝ),
      (continuous_angularPowerProfile hp z.property).comp continuous_subtype_val⟩,
    ⟨fun x => angularWeightedPowerDerivative p r (z : ℂ) (x : ℝ),
      (continuous_angularWeightedPowerDerivative_joint hp hp₁ hr hs).comp
        (continuous_const.prodMk continuous_id)⟩)

theorem continuous_angularWeightedProfilePair {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : 0 < r) (hs : 0 < r + p - 1) : Continuous (angularWeightedProfilePair hp hp₁ hr hs) := by
  apply Continuous.prodMk
  · exact ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_angularPowerProfile_joint hp)
  · exact ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_angularWeightedPowerDerivative_joint hp hp₁ hr hs)

theorem norm_angularPowerProfile_le {p : ℝ} (hp : 0 ≤ p) (z : ℂ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖angularPowerProfile p z x‖ ≤ ‖z‖ ^ p := by
  rw [angularPowerProfile, Complex.norm_cpow_real]
  apply Real.rpow_le_rpow (norm_nonneg _) _ hp
  have h := angularPairing_norm_le (d := z) (u := normalizedAngularDirection x)
    (show 0 ≤ x from hx.1) (show 0 ≤ 1 - x from sub_nonneg.mpr hx.2)
  simpa [normalizedAngularDirection, show x + (1 - x) = 1 by ring] using h

theorem norm_angularWeightedProfilePair_le {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : 0 < r) (hs : 0 < r + p - 1) (z : AngularHalfPlane) :
    ‖angularWeightedProfilePair hp hp₁ hr hs z‖ ≤ max 1 (2 * p) * ‖(z : ℂ)‖ ^ p := by
  let P := angularWeightedProfilePair hp hp₁ hr hs z
  have hPow : 0 ≤ ‖(z : ℂ)‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  have hA : ‖P.1‖ ≤ ‖(z : ℂ)‖ ^ p := by
    refine (ContinuousMap.norm_le _ hPow).2 ?_
    intro x
    exact norm_angularPowerProfile_le hp.le _ x.property
  have hC : 0 ≤ 2 * p * ‖(z : ℂ)‖ ^ p := by positivity
  have hB : ‖P.2‖ ≤ 2 * p * ‖(z : ℂ)‖ ^ p := by
    refine (ContinuousMap.norm_le _ hC).2 ?_
    intro x
    have h := norm_angularWeightedPowerDerivative_le hp hp₁ hr hs (z : ℂ) x.property
    refine h.trans (mul_le_of_le_one_right hC ?_)
    have hQ : 0 ≤ angularCenterWeight (x : ℝ) := abs_nonneg _
    have hQ' := Real.rpow_le_rpow hQ (angularCenterWeight_le_one x.property) hs.le
    exact hQ'.trans_eq (Real.one_rpow _)
  change max ‖P.1‖ ‖P.2‖ ≤ _
  refine max_le (hA.trans ?_) (hB.trans ?_)
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (2 * p)) hPow
  · exact mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 * p)) hPow

/-- The value and weighted derivative have a Bochner integral under the natural power moment. -/
theorem integrable_angularWeightedProfilePair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r) (hs : 0 < r + p - 1)
    {D : Ω → AngularHalfPlane} (hD : Measurable D)
    (hI : Integrable (fun x => ‖(D x : ℂ)‖ ^ p) μ) :
    Integrable (fun x => angularWeightedProfilePair hp hp₁ hr hs (D x)) μ := by
  have hS := (continuous_angularWeightedProfilePair hp hp₁ hr hs).stronglyMeasurable.comp_measurable hD
  exact (hI.const_mul (max 1 (2 * p))).mono' hS.aestronglyMeasurable
    (ae_of_all _ fun x => norm_angularWeightedProfilePair_le hp hp₁ hr hs (D x))

/-- Value evaluation on the angular segment is a continuous linear map. -/
def angularProfileValueEval (x : AngularSegment) : AngularProfilePair →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ x).comp (ContinuousLinearMap.fst ℂ _ _)

@[simp] theorem angularProfileValueEval_apply (x : AngularSegment) (F : AngularProfilePair) :
    angularProfileValueEval x F = F.1 x :=
  rfl

/-- Pointwise and Bochner expectations agree at every direction. -/
theorem angularProfileValueEval_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → AngularProfilePair} (hF : Integrable F μ) (x : AngularSegment) :
    angularProfileValueEval x (∫ t, F t ∂μ) = ∫ t, angularProfileValueEval x (F t) ∂μ :=
  ((angularProfileValueEval x).integral_comp_comm hF).symm

end LevyProbe
