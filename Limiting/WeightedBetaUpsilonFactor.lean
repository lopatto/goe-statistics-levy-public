module

public import Limiting.WeightedBetaGraphOperator
public import Limiting.AngularRadialLinearizationPair
public import Limiting.WeightedAngularUpsilon

/-! The normalized beta graph operator factors the exact angular fixed-point map. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

/-- The constant profile as an element of the weighted graph. -/
def weightedBetaGraphConstant {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (c : ℂ) :
    angularWeightedGraphSpace hr₁ :=
  (weightedBetaProfileCoordinates hr hr₁).symm (c, 0)

@[simp] theorem weightedBetaGraphConstant_coe {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (c : ℂ) :
    (weightedBetaGraphConstant hr hr₁ c : AngularProfilePair) =
      (ContinuousMap.const AngularSegment c, 0) := by
  apply Prod.ext
  · ext x
    have hZero : angularWeightedPrimitive hr₁ (0 : AngularContinuousFunctions) = 0 :=
      (angularWeightedPrimitiveCLM hr₁).map_zero
    rw [weightedBetaGraphConstant, weightedBetaProfileCoordinates_symm_fst,
      Submodule.coe_zero, hZero, ContinuousMap.zero_apply, add_zero, ContinuousMap.const_apply]
  · exact weightedBetaProfileCoordinates_symm_snd hr hr₁ _

/-- A graph norm ball around a real constant gives a pointwise real-part floor. -/
theorem realFloor_of_norm_sub_weightedBetaGraphConstant_le {r q t : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (F : angularWeightedGraphSpace hr₁)
    (hF : ‖F - weightedBetaGraphConstant hr hr₁ (q : ℂ)‖ ≤ t) (x : AngularSegment) :
    q - t ≤ (F.val.1 x).re := by
  let Ω := weightedBetaGraphConstant hr hr₁ (q : ℂ)
  have hPoint : ‖(Ω - F).val.1 x‖ ≤ ‖Ω - F‖ :=
    ((Ω - F).val.1.norm_coe_le_norm x).trans (le_max_left _ _)
  rw [norm_sub_rev] at hPoint
  have hRe := (Complex.re_le_norm ((Ω - F).val.1 x)).trans (hPoint.trans hF)
  change (Ω.val.1 x - F.val.1 x).re ≤ t at hRe
  rw [show Ω.val = (ContinuousMap.const AngularSegment (q : ℂ), 0) from
    weightedBetaGraphConstant_coe hr hr₁ _, ContinuousMap.const_apply, Complex.sub_re, Complex.ofReal_re] at hRe
  linarith

theorem angularBetaDerivativeCoefficient_seed_sq {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    angularBetaDerivativeCoefficient β = ((angularZeroSeedValue β : ℂ) ^ 2) := by
  rw [← Complex.ofReal_pow]
  apply congrArg Complex.ofReal
  exact (Real.sq_sqrt (div_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)).le
    (mul_nonneg hβ.le (Real.Gamma_pos_of_pos hβ).le))).symm

/-- Regard an angular operator as graph-valued using its graph membership. -/
def weightedBetaGraphUpsilon {r : ℝ} (hr₁ : r < 1)
    (U : ℂ → AngularProfilePair → AngularProfilePair) (z : ℂ)
    (F : angularWeightedGraphSpace hr₁) : angularWeightedGraphSpace hr₁ := by
  classical
  exact if h : U z F.val ∈ angularWeightedGraphSpace hr₁ then ⟨U z F.val, h⟩ else 0

theorem weightedBetaGraphUpsilon_coe {β r : ℝ} {hr₁ : r < 1}
    {U : ℂ → AngularProfilePair → AngularProfilePair} (hU : IsWeightedAngularUpsilon β hr₁ U)
    {z : ℂ} (hz : 0 < z.im) (F : angularWeightedGraphSpace hr₁)
    (hF : ∀ x : AngularSegment, 0 < (F.val.1 x).re) :
    (weightedBetaGraphUpsilon hr₁ U z F : AngularProfilePair) = U z F.val := by
  have hm := (hU z hz F.val F.property hF).1
  rw [weightedBetaGraphUpsilon, dite_eq_left hm]

theorem norm_negI_mul_weightedBeta (z : ℂ) : ‖-Complex.I * z‖ = ‖z‖ := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]

theorem negI_mul_re_nonneg_weightedBeta {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (-Complex.I * z).re := by
  simpa [neg_mul, Complex.I_mul_re] using hz

/-- On a smooth positive profile the angular map is the normalized beta graph
operator applied to the radial layer, with the exact source constant. -/
theorem weightedBetaGraphUpsilon_smooth_factor {β r a : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) (ha : 0 < a)
    {U : ℂ → AngularProfilePair → AngularProfilePair} (hU : IsWeightedAngularUpsilon β hr₁ U)
    {z : ℂ} (hz : 0 < z.im) {H d : ℝ → ℂ}
    (hH : Continuous H) (hd : Continuous d) (hHd : ∀ x, HasDerivAt H (d x) x)
    (hFloor : ∀ x ∈ Icc 0 1, a ≤ (H x).re) :
    let hh := negI_mul_re_nonneg_weightedBeta hz.le
    let F : angularWeightedGraphSpace hr₁ :=
      ⟨angularC1Pair hr hH hd, angularC1Pair_mem_graph hr hr₁ hH hd hHd⟩
    let R : angularWeightedGraphSpace hr₁ :=
      ⟨smoothAngularRadialProfile hβ hr ha hh hH hd hHd,
        smoothAngularRadialProfile_mem_graph hβ hr hr₁ ha hh hH hd hHd⟩
    weightedBetaGraphUpsilon hr₁ U z F =
      angularBetaDerivativeCoefficient β • weightedBetaGraphOperator hβ hβ₁ hr hr₁ R := by
  intro hh F R
  have hPos (x : AngularSegment) : 0 < (F.val.1 x).re := ha.trans_le (hFloor x x.property)
  have hSpec := hU z hz F.val F.property hPos
  let B := weightedBetaGraphOperator hβ hβ₁ hr hr₁
  let c := angularBetaDerivativeCoefficient β
  have hc : c ≠ 0 := by
    change angularBetaDerivativeCoefficient β ≠ 0
    rw [angularBetaDerivativeCoefficient_seed_sq hβ hβ₁]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (angularZeroSeedValue_pos hβ hβ₁).ne')
  apply Subtype.ext
  rw [weightedBetaGraphUpsilon_coe hU hz F hPos]
  apply AngularProfileCompatible.ext_value
    ((mem_angularWeightedGraphSpace_iff hr₁ _).1 hSpec.1).1
    ((mem_angularWeightedGraphSpace_iff hr₁ _).1 (c • B R).property).1
  ext x
  have hEq := hSpec.2 x
  change (U z F.val).1 x =
    angularUpsilonTransform β z (angularProfileHomogeneousExtension β F.val)
      (normalizedAngularDirection x) at hEq
  change (U z F.val).1 x = c * (B R).val.1 x
  rw [hEq, angularUpsilonTransform_eq_angularBetaOperator hβ hz.le F.val hPos x.property]
  change _ = c * (weightedBetaGraphOperator hβ hβ₁ hr hr₁ R).val.1 x
  rw [weightedBetaGraphOperator_apply hβ hβ₁ hr hr₁]
  change _ = c * (c⁻¹ * angularBetaOperator β (angularContinuousExtend R.val.1) x)
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  apply angularBetaOperator_congr_on_unit x.property
  intro y hy
  let Y : AngularSegment := ⟨y, hy⟩
  have hY : clampAngularSegment y = Y := clampAngularSegment_coe Y
  rw [angularContinuousExtend, hY]
  exact (angularSmoothRadial_eq_of_re_ge (-Complex.I * z) F.val hy rfl (hFloor y hy)).symm

end LevyProbe
