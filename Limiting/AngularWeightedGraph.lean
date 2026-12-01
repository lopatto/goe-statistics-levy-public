module

public import Limiting.AngularWeightedProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Recovering angular values from a weighted derivative and one base value. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology Interval

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- Retract the extended real coordinate to the first-quadrant segment. -/
def clampAngularSegment (x : ℝ) : AngularSegment :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_clampAngularSegment : Continuous clampAngularSegment := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

@[simp] theorem clampAngularSegment_coe (x : AngularSegment) : clampAngularSegment (x : ℝ) = x := by
  apply Subtype.ext
  change max 0 (min 1 (x : ℝ)) = (x : ℝ)
  rw [min_eq_right x.property.2, max_eq_right x.property.1]

/-- The inverse center weight is locally integrable exactly in the range needed here. -/
theorem intervalIntegrable_angularCenterWeight_neg_rpow {r : ℝ} (hr : r < 1) (a b : ℝ) :
    IntervalIntegrable (fun t => angularCenterWeight t ^ (-r)) volume a b := by
  let F := fun x : ℝ => |x| ^ (-r)
  have hEven (x : ℝ) : F x = F (-x) := by simp [F]
  have hPos (x : ℝ) (hx : 0 < x) : IntervalIntegrable F volume 0 x := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := x)
      (r := -r) (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le] at h ⊢
    refine h.congr_fun ?_ measurableSet_Ioc
    intro t ht
    change t ^ (-r) = |t| ^ (-r)
    rw [abs_of_nonneg ht.1.le]
  have hAll := intervalIntegrable_of_even hEven hPos (a := a - 1 / 2) (b := b - 1 / 2)
  have hShift := hAll.comp_sub_right (1 / 2)
  have hWeighted := hShift.const_mul ((2 : ℝ) ^ (-r))
  have hEnds (x : ℝ) : x - 1 / 2 + 1 / 2 = x := by ring
  simp only [hEnds] at hWeighted
  convert hWeighted using 1
  funext t
  change |2 * t - 1| ^ (-r) = (2 : ℝ) ^ (-r) * |t - 1 / 2| ^ (-r)
  rw [show 2 * t - 1 = 2 * (t - 1 / 2) by ring, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
    Real.mul_rpow (by norm_num) (abs_nonneg _)]

/-- An angular profile's weighted derivative converted back to a tangential derivative. -/
def angularUnweight (r : ℝ) (D : C(AngularSegment, ℂ)) (x : ℝ) : ℂ :=
  ((angularCenterWeight x ^ (-r) : ℝ) : ℂ) * D (clampAngularSegment x)

theorem measurable_angularUnweight (r : ℝ) (D : C(AngularSegment, ℂ)) :
    Measurable (angularUnweight r D) := by
  have hD : Continuous (fun x => D (clampAngularSegment x)) :=
    D.continuous.comp continuous_clampAngularSegment
  have hq : Continuous angularCenterWeight := by unfold angularCenterWeight; fun_prop
  unfold angularUnweight
  exact (Complex.measurable_ofReal.comp ((measurable_rpow_const (-r)).comp hq.measurable)).mul hD.measurable

theorem intervalIntegrable_angularUnweight {r : ℝ} (hr : r < 1)
    (D : C(AngularSegment, ℂ)) (a b : ℝ) : IntervalIntegrable (angularUnweight r D) volume a b := by
  have hInt := (intervalIntegrable_angularCenterWeight_neg_rpow hr a b).const_mul ‖D‖
  rw [intervalIntegrable_iff] at hInt ⊢
  refine hInt.mono' (measurable_angularUnweight r D).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hQ : 0 ≤ angularCenterWeight x ^ (-r) := Real.rpow_nonneg (abs_nonneg _) _
  rw [angularUnweight, norm_mul, Complex.norm_of_nonneg hQ, mul_comm ‖D‖]
  exact mul_le_mul_of_nonneg_left (D.norm_coe_le_norm _) hQ

/-- The continuous angular primitive anchored at the endpoint zero. -/
def angularWeightedPrimitive {r : ℝ} (hr : r < 1)
    (D : C(AngularSegment, ℂ)) : C(AngularSegment, ℂ) where
  toFun x := ∫ t in (0 : ℝ)..(x : ℝ), angularUnweight r D t
  continuous_toFun := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_angularUnweight hr D 0 1) (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    rw [uIcc_of_le zero_le_one] at h
    exact h.comp_continuous continuous_subtype_val Subtype.property

@[simp] theorem angularWeightedPrimitive_apply {r : ℝ} (hr : r < 1)
    (D : C(AngularSegment, ℂ)) (x : AngularSegment) :
    angularWeightedPrimitive hr D x = ∫ t in (0 : ℝ)..(x : ℝ), angularUnweight r D t := rfl

theorem hasDerivAt_angularWeightedPrimitive {r x : ℝ} (hr : r < 1)
    (D : C(AngularSegment, ℂ)) (hx : x ≠ 1 / 2) :
    HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, angularUnweight r D t) (angularUnweight r D x) x := by
  have hQ : Continuous angularCenterWeight := by unfold angularCenterWeight; fun_prop
  have hxQ : angularCenterWeight x ≠ 0 := by
    unfold angularCenterWeight
    rw [abs_ne_zero]
    intro h
    apply hx
    linarith
  have hWeight : ContinuousAt (fun y => angularCenterWeight y ^ (-r)) x :=
    hQ.continuousAt.rpow_const (Or.inl hxQ)
  have hD : Continuous (fun t => D (clampAngularSegment t)) :=
    D.continuous.comp continuous_clampAngularSegment
  have hCont : ContinuousAt (angularUnweight r D) x :=
    (Complex.continuous_ofReal.continuousAt.comp hWeight).mul hD.continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_angularUnweight hr D 0 x)
    (measurable_angularUnweight r D).stronglyMeasurable.stronglyMeasurableAtFilter hCont

/-- Differentiation of the angular primitive determines the weighted derivative uniquely. -/
theorem angularWeightedPrimitive_injective {r : ℝ} (hr : r < 1) :
    Function.Injective (angularWeightedPrimitive hr) := by
  intro F G hFG
  let f (t : ℝ) := F (clampAngularSegment t)
  let g (t : ℝ) := G (clampAngularSegment t)
  have hContF : Continuous f := F.continuous.comp continuous_clampAngularSegment
  have hContG : Continuous g := G.continuous.comp continuous_clampAngularSegment
  have hEq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x ≠ 1 / 2) : f x = g x := by
    have h : (fun y => ∫ t in (0 : ℝ)..y, angularUnweight r F t) =ᶠ[𝓝 x]
        (fun y => ∫ t in (0 : ℝ)..y, angularUnweight r G t) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact congrArg (fun H : C(AngularSegment, ℂ) => H ⟨y, hy.1.le, hy.2.le⟩) hFG
    have hDer := (hasDerivAt_angularWeightedPrimitive hr F hx₀).congr_of_eventuallyEq h.symm
    have hEq := hDer.unique (hasDerivAt_angularWeightedPrimitive hr G hx₀)
    have hQ : 0 < angularCenterWeight x := by
      unfold angularCenterWeight
      apply abs_pos.mpr
      intro hh
      apply hx₀
      linarith
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hQ (-r)).ne') hEq
  have hLeft : Set.EqOn f g (Ioo (0 : ℝ) (1 / 2)) := fun x hx =>
    hEq x ⟨hx.1, hx.2.trans (by norm_num)⟩ hx.2.ne
  have hRight : Set.EqOn f g (Ioo (1 / 2 : ℝ) 1) := fun x hx =>
    hEq x ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hx.1, hx.2⟩ hx.1.ne'
  have hL := hLeft.closure hContF hContG
  have hR := hRight.closure hContF hContG
  rw [closure_Ioo (by norm_num)] at hL hR
  ext x
  have h : f (x : ℝ) = g (x : ℝ) := by
    rcases le_total (x : ℝ) (1 / 2) with h | h
    · exact hL ⟨x.property.1, h⟩
    · exact hR ⟨h, x.property.2⟩
  simpa only [f, g, clampAngularSegment_coe] using h

private def angularSegmentZero : AngularSegment := ⟨0, le_refl _, zero_le_one⟩

/-- Compatibility of a value and derivative profile with tangential integration. -/
def AngularProfileCompatible {r : ℝ} (hr : r < 1) (F : AngularProfilePair) : Prop :=
  ∀ x : AngularSegment, F.1 x = F.1 ⟨0, le_refl _, zero_le_one⟩ + angularWeightedPrimitive hr F.2 x

/-- Compatible profiles are determined by their value component. -/
theorem AngularProfileCompatible.ext_value {r : ℝ} {hr : r < 1} {F G : AngularProfilePair}
    (hF : AngularProfileCompatible hr F) (hG : AngularProfileCompatible hr G) (h : F.1 = G.1) : F = G := by
  have hp : angularWeightedPrimitive hr F.2 = angularWeightedPrimitive hr G.2 := by
    ext x
    have hZero := congrArg (fun P : C(AngularSegment, ℂ) => P angularSegmentZero) h
    have hx := congrArg (fun P : C(AngularSegment, ℂ) => P x) h
    change F.1 angularSegmentZero = G.1 angularSegmentZero at hZero
    rw [hF x, hG x] at hx
    change F.1 angularSegmentZero + angularWeightedPrimitive hr F.2 x =
      G.1 angularSegmentZero + angularWeightedPrimitive hr G.2 x at hx
    rw [hZero] at hx
    exact add_left_cancel hx
  exact Prod.ext h (angularWeightedPrimitive_injective hr hp)

/-- The actual power profiles satisfy the weighted primitive relation even when the
unweighted derivative is singular at the midpoint. -/
theorem angularProfileCompatible_angularWeightedProfilePair {p r : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < r + p - 1)
    (z : AngularHalfPlane) :
    AngularProfileCompatible hr₁ (angularWeightedProfilePair hp hp₁ hr hs z) := by
  let F := angularWeightedProfilePair hp hp₁ hr hs z
  let f := angularPowerProfile p (z : ℂ)
  let D := angularUnweight r F.2
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hMid : t ≠ 1 / 2) : HasDerivAt f (D t) t := by
    let x : AngularSegment := ⟨t, ht⟩
    have hQ : 0 < angularCenterWeight t := by
      unfold angularCenterWeight
      apply abs_pos.mpr
      intro h
      apply hMid
      linarith
    have hD : D t = angularPowerDerivative p (z : ℂ) t := by
      change ((angularCenterWeight t ^ (-r) : ℝ) : ℂ) * F.2 (clampAngularSegment (x : ℝ)) = _
      rw [clampAngularSegment_coe]
      change ((angularCenterWeight t ^ (-r) : ℝ) : ℂ) *
        (((angularCenterWeight t ^ r : ℝ) : ℂ) * angularPowerDerivative p (z : ℂ) t) = _
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hQ, neg_add_cancel, Real.rpow_zero,
        Complex.ofReal_one, one_mul]
    rw [hD]
    by_cases hz : (z : ℂ) = 0
    · have hP : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      simp only [f, hz, angularPowerDerivative, Complex.zero_im, mul_zero, Complex.ofReal_zero, zero_mul]
      have hZero : angularPowerProfile p 0 = fun _ => 0 := by
        funext y
        simp [angularPowerProfile, angularPairing, Complex.zero_cpow hP]
      rw [hZero]
      exact hasDerivAt_const t (0 : ℂ)
    · refine hasDerivAt_angularPowerProfile z.property ?_
      have hNorm := norm_angularPairing_normalizedAngularDirection_ge (z : ℂ) (angularCenterWeight_le_one ht)
      have hPos : 0 < ‖(z : ℂ)‖ * angularCenterWeight t := mul_pos (norm_pos_iff.mpr hz) hQ
      exact norm_pos_iff.mp (hPos.trans_le hNorm)
  have hInt (a b : ℝ) := intervalIntegrable_angularUnweight hr₁ F.2 a b
  have hLocal {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
      (hSide : ∀ t ∈ Ioo a b, t ≠ (1 / 2 : ℝ)) :
      (∫ t in a..b, D t) = f b - f a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (continuous_angularPowerProfile hp z.property).continuousOn ?_ (hInt a b)
    intro t ht
    exact hF t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩ (hSide t ht)
  intro x
  change f (x : ℝ) = f 0 + ∫ t in (0 : ℝ)..(x : ℝ), D t
  by_cases hx : (x : ℝ) ≤ 1 / 2
  · rw [hLocal le_rfl x.property.2 x.property.1 (fun t ht => (ht.2.trans_le hx).ne)]
    ring
  · have hHalf : (1 / 2 : ℝ) ≤ (x : ℝ) := le_of_lt (lt_of_not_ge hx)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt 0 (1 / 2)) (hInt (1 / 2) (x : ℝ)),
      hLocal le_rfl (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun t ht => ht.2.ne),
      hLocal (by norm_num : (0 : ℝ) ≤ 1 / 2) x.property.2 hHalf (fun t ht => ht.1.ne')]
    ring

end LevyProbe
