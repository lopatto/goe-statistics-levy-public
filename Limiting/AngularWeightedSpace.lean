module

public import Limiting.AngularWeightedGraph
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The closed graph for the continuous value and weighted derivative of an angular profile. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology Interval

namespace LevyProbe

theorem norm_angularWeightedPrimitive_le {r : ℝ} (hr : r < 1)
    (D : C(AngularSegment, ℂ)) :
    ‖angularWeightedPrimitive hr D‖ ≤ (∫ t in Ioc (0 : ℝ) 1, angularCenterWeight t ^ (-r)) * ‖D‖ := by
  let w (t : ℝ) := angularCenterWeight t ^ (-r)
  have hw (t : ℝ) : 0 ≤ w t := Real.rpow_nonneg (abs_nonneg _) _
  have hWin := intervalIntegrable_angularCenterWeight_neg_rpow hr 0 1
  refine (ContinuousMap.norm_le _ (mul_nonneg (integral_nonneg hw) (norm_nonneg D))).2 ?_
  intro x
  have hN := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (μ := volume) (f := angularUnweight r D) (a := (0 : ℝ)) (b := (x : ℝ))
  rw [uIoc_of_le x.property.1] at hN
  change ‖∫ t in (0 : ℝ)..(x : ℝ), angularUnweight r D t‖ ≤ _
  refine hN.trans ?_
  have hI := (intervalIntegrable_angularUnweight hr D 0 (x : ℝ)).1.norm
  have hwx : IntegrableOn w (Ioc (0 : ℝ) (x : ℝ)) := hWin.1.mono_set
    (fun t ht => ⟨ht.1, ht.2.trans x.property.2⟩)
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) (x : ℝ), ‖D‖ * w t := by
      refine integral_mono_ae hI (hwx.const_mul ‖D‖) (ae_of_all _ fun t => ?_)
      change ‖((w t : ℝ) : ℂ) * D (clampAngularSegment t)‖ ≤ ‖D‖ * w t
      rw [norm_mul, Complex.norm_of_nonneg (hw t), mul_comm ‖D‖]
      exact mul_le_mul_of_nonneg_left (D.norm_coe_le_norm _) (hw t)
    _ ≤ _ := by
      rw [integral_const_mul, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg D)
      exact setIntegral_mono_set hWin.1 (ae_of_all _ hw)
        (ae_of_all _ fun t ht => ⟨ht.1, ht.2.trans x.property.2⟩)

/-- Weighted differentiation can be inverted by a bounded linear primitive. -/
def angularWeightedPrimitiveCLM {r : ℝ} (hr : r < 1) :
    C(AngularSegment, ℂ) →L[ℂ] C(AngularSegment, ℂ) := by
  let L : C(AngularSegment, ℂ) →ₗ[ℂ] C(AngularSegment, ℂ) :=
    { toFun := angularWeightedPrimitive hr
      map_add' := by
        intro D E
        ext x
        simp only [angularWeightedPrimitive_apply, ContinuousMap.add_apply]
        have h : angularUnweight r (D + E) = fun t => angularUnweight r D t + angularUnweight r E t := by
          funext t
          simp [angularUnweight, mul_add]
        rw [h, intervalIntegral.integral_add (intervalIntegrable_angularUnweight hr D _ _)
          (intervalIntegrable_angularUnweight hr E _ _)]
      map_smul' := by
        intro c D
        ext x
        simp only [angularWeightedPrimitive_apply, ContinuousMap.smul_apply, RingHom.id_apply]
        have h : angularUnweight r (c • D) = fun t => c * angularUnweight r D t := by
          funext t
          simp only [angularUnweight, ContinuousMap.smul_apply, smul_eq_mul]
          ring
        rw [h, intervalIntegral.integral_const_mul]
        rfl }
  exact L.mkContinuous _ (norm_angularWeightedPrimitive_le hr)

@[simp] theorem angularWeightedPrimitiveCLM_apply {r : ℝ} (hr : r < 1)
    (D : C(AngularSegment, ℂ)) : angularWeightedPrimitiveCLM hr D = angularWeightedPrimitive hr D :=
  rfl

def angularWeightedCompatibilityResidual {r : ℝ} (hr : r < 1) :
    AngularProfilePair →L[ℂ] C(AngularSegment, ℂ) :=
  ContinuousLinearMap.fst ℂ _ _ -
    (ContinuousLinearMap.const ℂ AngularSegment).comp
      (angularProfileValueEval ⟨0, le_refl _, zero_le_one⟩) -
    (angularWeightedPrimitiveCLM hr).comp (ContinuousLinearMap.snd ℂ _ _)

/-- The closed linear space of compatible profiles whose weighted derivative vanishes
at the center, as it does in the weighted completion with positive weight exponent. -/
def angularWeightedGraphSpace {r : ℝ} (hr : r < 1) : Submodule ℂ AngularProfilePair :=
  (angularWeightedCompatibilityResidual hr).ker ⊓
    ((ContinuousMap.evalCLM ℂ ⟨1 / 2, by norm_num, by norm_num⟩).comp (ContinuousLinearMap.snd ℂ _ _)).ker

theorem mem_angularWeightedGraphSpace_iff {r : ℝ} (hr : r < 1) (F : AngularProfilePair) :
    F ∈ angularWeightedGraphSpace hr ↔
      AngularProfileCompatible hr F ∧ F.2 ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by
  rw [angularWeightedGraphSpace, Submodule.mem_inf]
  change angularWeightedCompatibilityResidual hr F = 0 ∧
    F.2 ⟨1 / 2, by norm_num, by norm_num⟩ = 0 ↔ _
  constructor
  · rintro ⟨h, hMid⟩
    refine ⟨fun x => ?_, hMid⟩
    have hx := congrArg (fun G : C(AngularSegment, ℂ) => G x) h
    change F.1 x - F.1 ⟨0, le_refl _, zero_le_one⟩ - angularWeightedPrimitive hr F.2 x = 0 at hx
    exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hx)
  · rintro ⟨h, hMid⟩
    refine ⟨?_, hMid⟩
    ext x
    change F.1 x - F.1 ⟨0, le_refl _, zero_le_one⟩ - angularWeightedPrimitive hr F.2 x = 0
    rw [h x]
    ring

theorem isClosed_angularWeightedGraphSpace {r : ℝ} (hr : r < 1) :
    IsClosed (angularWeightedGraphSpace hr : Set AngularProfilePair) := by
  rw [angularWeightedGraphSpace, Submodule.coe_inf]
  exact (ContinuousLinearMap.isClosed_ker _).inter (ContinuousLinearMap.isClosed_ker _)

theorem angularWeightedProfilePair_mem_graph {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < r + p - 1) (z : AngularHalfPlane) :
    angularWeightedProfilePair hp hp₁ hr hs z ∈ angularWeightedGraphSpace hr₁ := by
  refine (mem_angularWeightedGraphSpace_iff hr₁ _).2
    ⟨angularProfileCompatible_angularWeightedProfilePair hp hp₁ hr hr₁ hs z, ?_⟩
  change angularWeightedPowerDerivative p r (z : ℂ) (1 / 2) = 0
  simp [angularWeightedPowerDerivative, angularCenterWeight, Real.zero_rpow hr.ne']

end LevyProbe
