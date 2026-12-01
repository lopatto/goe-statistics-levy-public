module

public import Limiting.AngularBetaMarkovOperator
public import Limiting.AngularWeightedCompletion

/-! Weighted derivative coordinates for the reflected angular beta transition. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

/-- The positive-weight derivative coordinate vanishes at the center. At zero weight
there is no vanishing condition. -/
def weightedBetaDerivativeSpace (r : ℝ) : Submodule ℂ AngularContinuousFunctions :=
  if 0 < r then (ContinuousMap.evalCLM ℂ angularSegmentCenter).ker else ⊤

theorem mem_weightedBetaDerivativeSpace {r : ℝ} {D : AngularContinuousFunctions} :
    D ∈ weightedBetaDerivativeSpace r ↔ (0 < r → D angularSegmentCenter = 0) := by
  by_cases hr : 0 < r <;> simp [weightedBetaDerivativeSpace, hr]

theorem isClosed_weightedBetaDerivativeSpace (r : ℝ) :
    IsClosed (weightedBetaDerivativeSpace r : Set AngularContinuousFunctions) := by
  by_cases hr : 0 < r
  · simpa [weightedBetaDerivativeSpace, hr] using
      (ContinuousLinearMap.isClosed_ker (ContinuousMap.evalCLM ℂ angularSegmentCenter))
  · simp [weightedBetaDerivativeSpace, hr]

instance seminormedAddCommGroup_weightedBetaDerivativeSpace (r : ℝ) :
    SeminormedAddCommGroup (weightedBetaDerivativeSpace r) :=
  NormedAddCommGroup.toSeminormedAddCommGroup

instance normedSpace_weightedBetaDerivativeSpace (r : ℝ) :
    NormedSpace ℂ (weightedBetaDerivativeSpace r) where
  norm_smul_le c D := norm_smul_le c (D : AngularContinuousFunctions)

instance boundedSMul_weightedBetaDerivativeSpace (r : ℝ) :
    IsBoundedSMul ℂ (weightedBetaDerivativeSpace r) := by
  apply IsBoundedSMul.of_norm_smul_le
  intro c D
  exact norm_smul_le c (D : AngularContinuousFunctions)

instance topologicalAddGroup_weightedBetaDerivativeSpace (r : ℝ) :
    IsTopologicalAddGroup (weightedBetaDerivativeSpace r) :=
  Topology.IsInducing.isTopologicalAddGroup
    (weightedBetaDerivativeSpace r).subtype.toAddMonoidHom Topology.IsInducing.subtypeVal

instance completeSpace_weightedBetaDerivativeSpace (r : ℝ) :
    CompleteSpace (weightedBetaDerivativeSpace r) :=
  (isClosed_weightedBetaDerivativeSpace r).completeSpace_coe

/-- Multiply continuous angular functions by the given nonnegative power of the center weight. -/
def weightedBetaMultiply {r : ℝ} (hr : 0 ≤ r) :
    AngularContinuousFunctions →L[ℂ] AngularContinuousFunctions := by
  let w : C(AngularSegment, ℂ) :=
    ⟨fun x => ((angularCenterWeight (x : ℝ) ^ r : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (((Real.continuous_rpow_const hr).comp
          (show Continuous angularCenterWeight by unfold angularCenterWeight; fun_prop)).comp
            continuous_subtype_val)⟩
  let L : AngularContinuousFunctions →ₗ[ℂ] AngularContinuousFunctions :=
    { toFun := fun f => w * f
      map_add' := fun f g => mul_add w f g
      map_smul' := by
        intro c f
        ext x
        simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }
  refine L.mkContinuous 1 fun f => ?_
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
  intro x
  change ‖((angularCenterWeight (x : ℝ) ^ r : ℝ) : ℂ) * f x‖ ≤ _
  have hWeight : 0 ≤ angularCenterWeight (x : ℝ) := abs_nonneg _
  rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hWeight r)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hWeight
    (angularCenterWeight_le_one x.property) hr)).trans (f.norm_coe_le_norm x)

@[simp] theorem weightedBetaMultiply_apply {r : ℝ} (hr : 0 ≤ r)
    (f : AngularContinuousFunctions) (x : AngularSegment) :
    weightedBetaMultiply hr f x = ((angularCenterWeight (x : ℝ) ^ r : ℝ) : ℂ) * f x :=
  rfl

/-- The densely defined coordinates of an unweighted continuous derivative. -/
def weightedBetaCoordinate {r : ℝ} (hr : 0 ≤ r) :
    AngularContinuousFunctions →L[ℂ] weightedBetaDerivativeSpace r :=
  (weightedBetaMultiply hr).codRestrict _ fun f =>
    mem_weightedBetaDerivativeSpace.mpr fun h => by
      rw [weightedBetaMultiply_apply]
      simp [angularSegmentCenter, angularCenterWeight, Real.zero_rpow h.ne']

@[simp] theorem weightedBetaCoordinate_apply {r : ℝ} (hr : 0 ≤ r)
    (f : AngularContinuousFunctions) (x : AngularSegment) :
    (weightedBetaCoordinate hr f : AngularContinuousFunctions) x =
      ((angularCenterWeight (x : ℝ) ^ r : ℝ) : ℂ) * f x :=
  rfl

@[simp] theorem weightedBetaCoordinate_zero (f : AngularContinuousFunctions) :
    (weightedBetaCoordinate (r := 0) le_rfl f : AngularContinuousFunctions) = f := by
  ext x
  rw [weightedBetaCoordinate_apply]
  simp

theorem injective_weightedBetaCoordinate {r : ℝ} (hr : 0 ≤ r) :
    Function.Injective (weightedBetaCoordinate hr) := by
  intro f g h
  have hOff (x : AngularSegment) (hx : (x : ℝ) ≠ 1 / 2) : f x = g x := by
    have he := congrArg (fun D : weightedBetaDerivativeSpace r =>
      (D : AngularContinuousFunctions) x) h
    rw [weightedBetaCoordinate_apply, weightedBetaCoordinate_apply] at he
    have hPos : 0 < angularCenterWeight (x : ℝ) := by
      apply abs_pos.mpr
      intro heq
      exact hx (by linarith)
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hPos _).ne') he
  have hI : EqOn (angularContinuousExtend f) (angularContinuousExtend g) (Ioo 0 (1 / 2)) := by
    intro x hx
    let y : AngularSegment := ⟨x, hx.1.le, by linarith [hx.2]⟩
    simpa [angularContinuousExtend, ← show (y : ℝ) = x from rfl] using hOff y hx.2.ne
  have hC := hI.closure (continuous_angularContinuousExtend f) (continuous_angularContinuousExtend g)
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)] at hC
  have hMid := hC (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) from ⟨by norm_num, le_rfl⟩)
  ext x
  by_cases hx : (x : ℝ) = 1 / 2
  · simpa [← hx, angularContinuousExtend] using hMid
  · exact hOff x hx

/-- Regularization of the weighted graph gives density of continuous unweighted derivatives. -/
theorem denseRange_weightedBetaCoordinate {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    DenseRange (weightedBetaCoordinate hr) := by
  intro D
  rcases hr.eq_or_lt with h | hp
  · subst r
    exact subset_closure ⟨(D : AngularContinuousFunctions), Subtype.ext (weightedBetaCoordinate_zero _)⟩
  let F : AngularProfilePair :=
    (angularWeightedPrimitive hr₁ (D : AngularContinuousFunctions), D)
  have hF : F ∈ angularWeightedGraphSpace hr₁ := by
    apply (mem_angularWeightedGraphSpace_iff hr₁ F).2
    refine ⟨fun x => ?_, mem_weightedBetaDerivativeSpace.mp D.property hp⟩
    change angularWeightedPrimitive hr₁ D x =
      angularWeightedPrimitive hr₁ D ⟨0, le_rfl, zero_le_one⟩ + angularWeightedPrimitive hr₁ D x
    simp
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  change F ∈ (angularWeightedGraphSpace hr₁ : Set AngularProfilePair) at hF
  rw [← closure_angularC1Pairs_eq_graph hp hr₁] at hF
  obtain ⟨G, ⟨f, d, hf, hd, hderiv, rfl⟩, hDist⟩ := Metric.mem_closure_iff.mp hF ε hε
  let d₀ : AngularContinuousFunctions := ⟨fun x => d (x : ℝ), hd.comp continuous_subtype_val⟩
  refine ⟨weightedBetaCoordinate hr d₀, ⟨d₀, rfl⟩, ?_⟩
  have hEq : (weightedBetaCoordinate hr d₀ : AngularContinuousFunctions) =
      (angularC1Pair hp hf hd).2 := by
    ext x
    rfl
  rw [Subtype.dist_eq, hEq, dist_eq_norm]
  rw [dist_eq_norm, Prod.norm_def] at hDist
  exact (le_max_right _ _).trans_lt hDist

/-- Raising the exponent multiplies an existing derivative coordinate by the difference
of the center weights. -/
def weightedBetaEmbedding {q r : ℝ} (hqr : q ≤ r) :
    weightedBetaDerivativeSpace q →L[ℂ] weightedBetaDerivativeSpace r :=
  ((weightedBetaMultiply (sub_nonneg.mpr hqr)).comp (weightedBetaDerivativeSpace q).subtypeL).codRestrict _
    fun D => mem_weightedBetaDerivativeSpace.mpr fun hr => by
      change weightedBetaMultiply (sub_nonneg.mpr hqr) D angularSegmentCenter = 0
      rw [weightedBetaMultiply_apply]
      rcases hqr.eq_or_lt with h | h
      · rw [mem_weightedBetaDerivativeSpace.mp D.property (h ▸ hr), mul_zero]
      · simp [angularCenterWeight, angularSegmentCenter, Real.zero_rpow (sub_pos.mpr h).ne']

@[simp] theorem weightedBetaEmbedding_apply {q r : ℝ} (hqr : q ≤ r)
    (D : weightedBetaDerivativeSpace q) (x : AngularSegment) :
    (weightedBetaEmbedding hqr D : AngularContinuousFunctions) x =
      ((angularCenterWeight (x : ℝ) ^ (r - q) : ℝ) : ℂ) * (D : AngularContinuousFunctions) x :=
  rfl

theorem weightedBetaEmbedding_coordinate {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r)
    (f : AngularContinuousFunctions) :
    weightedBetaEmbedding hqr (weightedBetaCoordinate hq f) =
      weightedBetaCoordinate (hq.trans hqr) f := by
  apply Subtype.ext
  ext x
  rw [weightedBetaEmbedding_apply, weightedBetaCoordinate_apply, weightedBetaCoordinate_apply,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add_of_nonneg
      (show 0 ≤ angularCenterWeight (x : ℝ) from abs_nonneg _) (sub_nonneg.mpr hqr) hq, sub_add_cancel]

end LevyProbe
