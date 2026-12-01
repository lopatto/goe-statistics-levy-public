module

public import Gaussian.ShortRangeMaskedVariation
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Reciprocal-mask forces are differentiable in the sup norm along simple paths. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The scalar coordinate projection on the compact path norm. -/
def dysonWindowCoordinate {n : ℕ} {T : ℝ} (i : Fin n) :
    DysonWindowPath n T →L[ℝ] C(Icc (0:ℝ) T,ℝ) :=
  (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).compLeftContinuous ℝ _

/-- Combine finitely many real paths into one vector path. The sup norm bound is one. -/
def dysonWindowPack (n : ℕ) (T : ℝ) :
    (Fin n → C(Icc (0:ℝ) T,ℝ)) →L[ℝ] DysonWindowPath n T :=
  ({toFun := ContinuousMap.pi
    map_add' := by intros; rfl
    map_smul' := by intros; rfl} :
    (Fin n → C(Icc (0:ℝ) T,ℝ)) →ₗ[ℝ] DysonWindowPath n T).mkContinuous 1 (by
    intro F
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro t
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact (ContinuousMap.norm_coe_le_norm (F i) t).trans (norm_le_pi_norm F i))

/-- The reciprocal of a gap path, with the self-interaction set to zero. -/
def dysonWindowGapReciprocal {n : ℕ} {T : ℝ} (X : DysonWindowPath n T) (i j : Fin n) :
    C(Icc (0:ℝ) T,ℝ) :=
  if i=j then 0 else Ring.inverse (dysonWindowCoordinate i X-dysonWindowCoordinate j X)

private theorem dysonWindowGapReciprocal_apply {n : ℕ} {T : ℝ} {X : DysonWindowPath n T}
    (hX : ∀ t, Function.Injective (X t)) (t : Icc (0:ℝ) T) (i j : Fin n) :
    dysonWindowGapReciprocal X i j t = (X t i-X t j)⁻¹ := by
  unfold dysonWindowGapReciprocal
  by_cases h : i=j
  · subst j
    simp
  · rw [ite_eq_right h]
    let c := dysonWindowCoordinate i X-dysonWindowCoordinate j X
    have hC : IsUnit c := (ContinuousMap.isUnit_iff_forall_ne_zero c).2
      (fun s => sub_ne_zero.2 fun e => h (hX s e))
    let u := hC.unit
    have hU : (u : C(Icc (0:ℝ) T,ℝ)) = c := hC.unit_spec
    have hProd : c t * ((↑u⁻¹ : C(Icc (0:ℝ) T,ℝ)) t) = 1 := by
      rw [← hU]
      exact congrArg (fun M : C(Icc (0:ℝ) T,ℝ) => M t) u.mul_inv
    change (Ring.inverse c) t = (c t)⁻¹
    rw [← hU,Ring.inverse_unit]
    exact eq_inv_of_mul_eq_one_right hProd

private theorem hasDerivWithinAt_dysonWindowGapReciprocal {n : ℕ} {T : ℝ}
    {Z : ℝ → DysonWindowPath n T} {D : DysonWindowPath n T} {L : Set ℝ} {α : ℝ}
    (hZ : HasDerivWithinAt Z D L α) (hSimple : ∀ t, Function.Injective (Z α t)) (i j : Fin n) :
    HasDerivWithinAt (fun β => dysonWindowGapReciprocal (Z β) i j)
      (-(dysonWindowGapReciprocal (Z α) i j *
        (dysonWindowCoordinate i D-dysonWindowCoordinate j D) *
        dysonWindowGapReciprocal (Z α) i j)) L α := by
  by_cases h : i=j
  · simp only [dysonWindowGapReciprocal,ite_eq_left h,zero_mul,neg_zero]
    exact hasDerivWithinAt_const α L 0
  · simp only [dysonWindowGapReciprocal,ite_eq_right h]
    let c (β : ℝ) := dysonWindowCoordinate i (Z β)-dysonWindowCoordinate j (Z β)
    let d := dysonWindowCoordinate i D-dysonWindowCoordinate j D
    have hc : HasDerivWithinAt c d L α :=
      ((dysonWindowCoordinate i).hasFDerivAt.comp_hasDerivWithinAt α hZ).sub
        ((dysonWindowCoordinate j).hasFDerivAt.comp_hasDerivWithinAt α hZ)
    have hC : IsUnit (c α) := (ContinuousMap.isUnit_iff_forall_ne_zero (c α)).2
      (fun t => sub_ne_zero.2 fun e => h (hSimple t e))
    let u := hC.unit
    have hU : (u : C(Icc (0:ℝ) T,ℝ)) = c α := hC.unit_spec
    have hR := (hasFDerivAt_ringInverse (𝕜:=ℝ) u).comp_hasDerivWithinAt_of_eq α hc hU.symm
    have hInv : Ring.inverse (c α) = ↑u⁻¹ := by rw [← hU,Ring.inverse_unit]
    change HasDerivWithinAt (fun β => Ring.inverse (c β)) (-(Ring.inverse (c α)*d*Ring.inverse (c α))) L α
    rw [hInv]
    exact hR

/-- The masked reciprocal force as a vector path, using inversion in the scalar path algebra. -/
def shortRangeMaskedRepulsionPath {n : ℕ} {T : ℝ} (J : Fin n → Finset (Fin n))
    (N : ℝ) (X : DysonWindowPath n T) : DysonWindowPath n T :=
  dysonWindowPack n T fun i => N⁻¹ • ∑ j ∈ J i, dysonWindowGapReciprocal X i j

/-- For a simple path the abstract path-algebra force is exactly the reciprocal force at each
time. This includes zero diagonal contributions. -/
theorem shortRangeMaskedRepulsionPath_eval_of_simple {n : ℕ} {T : ℝ} (J : Fin n → Finset (Fin n))
    (N : ℝ) {X : DysonWindowPath n T} (hX : ∀ t, Function.Injective (X t)) (t : Icc (0:ℝ) T) :
    shortRangeMaskedRepulsionPath J N X t = shortRangeMaskedDysonRepulsion J N (X t) := by
  funext i
  change (N⁻¹ • ∑ j ∈ J i, dysonWindowGapReciprocal X i j) t =
    N⁻¹ * ∑ j ∈ J i, (X t i-X t j)⁻¹
  simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sum_apply]
  rw [Finset.sum_congr rfl (fun j _ => dysonWindowGapReciprocal_apply hX t i j)]

/-- The derivative of an exterior reciprocal force is the masked reciprocal-square generator
applied to the derivative of the original path. The conclusion holds in the full path norm. -/
theorem exists_shortRangeMaskedRepulsionPath_derivative {n : ℕ} {T : ℝ}
    (J : Fin n → Finset (Fin n)) (N : ℝ)
    {Z : ℝ → DysonWindowPath n T} {D : DysonWindowPath n T} {L : Set ℝ} {α : ℝ}
    (hZ : HasDerivWithinAt Z D L α) (hSimple : ∀ t, Function.Injective (Z α t)) :
    ∃ E : DysonWindowPath n T,
      HasDerivWithinAt (fun β => shortRangeMaskedRepulsionPath J N (Z β)) E L α ∧
      ∀ t, E t = shortRangeGenerator (shortRangeMaskedComparisonRate J N (Z α t) (Z α t)) (D t) := by
  let c (i j : Fin n) := dysonWindowGapReciprocal (Z α) i j
  let V (i : Fin n) := N⁻¹ • ∑ j ∈ J i,
    -(c i j * (dysonWindowCoordinate i D-dysonWindowCoordinate j D) * c i j)
  let E := dysonWindowPack n T V
  have hC (i : Fin n) : HasDerivWithinAt
      (fun β => N⁻¹ • ∑ j ∈ J i, dysonWindowGapReciprocal (Z β) i j) (V i) L α := by
    have hSum : HasDerivWithinAt (fun β => ∑ j ∈ J i, dysonWindowGapReciprocal (Z β) i j)
        (∑ j ∈ J i, -(c i j*(dysonWindowCoordinate i D-dysonWindowCoordinate j D)*c i j)) L α :=
      HasDerivWithinAt.fun_sum fun j _ => hasDerivWithinAt_dysonWindowGapReciprocal hZ hSimple i j
    exact hSum.const_smul N⁻¹
  have hE := (dysonWindowPack n T).hasFDerivAt.comp_hasDerivWithinAt α (hasDerivWithinAt_pi.2 hC)
  refine ⟨E,hE,?_⟩
  intro t
  funext i
  change (V i) t = ∑ j, shortRangeMaskedComparisonRate J N (Z α t) (Z α t) i j*(D t j-D t i)
  unfold V c
  simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sum_apply,ContinuousMap.neg_apply,
    ContinuousMap.mul_apply,ContinuousMap.sub_apply,dysonWindowGapReciprocal_apply hSimple]
  rw [Finset.mul_sum]
  simp only [shortRangeMaskedComparisonRate,ite_mul,zero_mul]
  rw [← Finset.sum_filter,show Finset.univ.filter (fun j => j ∈ J i)=J i from by ext j; simp]
  refine Finset.sum_congr rfl fun j _ => ?_
  change N⁻¹ * (-((Z α t i-Z α t j)⁻¹*(D t i-D t j)*(Z α t i-Z α t j)⁻¹)) =
    N⁻¹ * ((Z α t i-Z α t j)*(Z α t i-Z α t j))⁻¹*(D t j-D t i)
  rw [← pow_two,← inv_pow,pow_two]
  ring

end LevyProbe
