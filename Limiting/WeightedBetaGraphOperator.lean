module

public import Limiting.WeightedBetaProfile
public import Limiting.WeightedBetaInverse
public import Limiting.AngularBetaConstant
public import Limiting.SmoothWeightedUpsilon

/-! The normalized beta operator in the weighted profile graph and its shifted inverse. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace LevyProbe

private theorem angularBetaDerivativeCoefficient_ne_zero {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    angularBetaDerivativeCoefficient β ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁))
    (mul_pos hβ (Real.Gamma_pos_of_pos hβ))).ne'

/-- The exact normalized compensated beta integral as a bounded evaluation on the graph. -/
def normalizedBetaEval {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) (x : AngularSegment) : angularWeightedGraphSpace hr₁ →L[ℂ] ℂ := by
  let G := angularWeightedGraphSpace hr₁
  let c := (angularBetaDerivativeCoefficient β)⁻¹
  let V (F : G) := angularContinuousExtend F.val.1
  let A (F : G) := c * angularBetaOperator β (V F) x
  have hx : (x : ℝ) ∈ Icc 0 1 := x.property
  have hSub (F H : G) : A (F - H) = A F - A H := by
    unfold A
    have hV : V (F - H) = fun x => V F x - V H x := by
      funext x
      rfl
    rw [hV, angularBetaOperator_sub_of_weightedGraph hβ hβ₁ hr hr₁ hx F.val H.val
      F.property H.property (V F) (V H) (fun _ _ => rfl) (fun _ _ => rfl), mul_sub]
  let L : G →ₗ[ℂ] ℂ :=
    { toFun := A
      map_add' := by
        intro F H
        have h := hSub (F + H) H
        rw [show F + H - H = F by abel] at h
        exact (eq_sub_iff_add_eq.mp h).symm
      map_smul' := by
        intro a F
        change A (a • F) = a * A F
        unfold A
        have hV : V (a • F) = fun x => a * V F x := by
          funext x
          rfl
        rw [hV, angularBetaOperator_scale]
        ring }
  let hBound := exists_norm_angularBetaOperator_le_of_weightedGraph hβ hβ₁ hr hr₁
  let B := Classical.choose hBound
  have hBd := (Classical.choose_spec hBound).2
  refine L.mkContinuous (‖c‖ * B) fun F => ?_
  change ‖A F‖ ≤ ‖c‖ * B * ‖F‖
  unfold A
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hBd x hx F.val F.property (V F) (fun _ _ => rfl))
    (norm_nonneg _)

theorem normalizedBetaEval_apply {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) (x : AngularSegment) (F : angularWeightedGraphSpace hr₁) :
    normalizedBetaEval hβ hβ₁ hr hr₁ x F = (angularBetaDerivativeCoefficient β)⁻¹ *
      angularBetaOperator β (angularContinuousExtend F.val.1) x := rfl

abbrev normalizedBetaAtLeft {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) : angularWeightedGraphSpace hr₁ →L[ℂ] ℂ :=
  normalizedBetaEval hβ hβ₁ hr hr₁ angularSegmentLeft

private theorem normalizedBetaAtLeft_constant {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) (c : ℂ) :
    normalizedBetaAtLeft hβ hβ₁ hr hr₁ ((weightedBetaProfileCoordinates hr hr₁).symm (c, 0)) = c := by
  rw [normalizedBetaEval_apply]
  change _ * angularBetaOperator β _ 0 = _
  have hVal : angularContinuousExtend
      ((weightedBetaProfileCoordinates hr hr₁).symm (c, 0)).val.1 = fun _ => c := by
    funext x
    rw [angularContinuousExtend, weightedBetaProfileCoordinates_symm_fst]
    have hZero : angularWeightedPrimitive hr₁ (0 : AngularContinuousFunctions) = 0 :=
      (angularWeightedPrimitiveCLM hr₁).map_zero
    rw [Submodule.coe_zero, hZero, ContinuousMap.zero_apply, add_zero]
  rw [hVal]
  have hScale := angularBetaOperator_scale β (fun _ => (1 : ℂ)) c 0
  simp only [mul_one] at hScale
  rw [hScale]
  have hOne : angularBetaOperator β (fun _ => 1) 0 = angularBetaDerivativeCoefficient β :=
    angularBetaOperator_one hβ hβ₁ ⟨le_rfl, zero_le_one⟩
  rw [hOne, ← mul_assoc, mul_comm ((angularBetaDerivativeCoefficient β)⁻¹) c, mul_assoc,
    inv_mul_cancel₀ (angularBetaDerivativeCoefficient_ne_zero hβ hβ₁), mul_one]

/-- The exact normalized beta operator on the angular graph, obtained from its
endpoint value and the weighted extension of its derivative action. -/
def weightedBetaGraphOperator {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) : angularWeightedGraphSpace hr₁ →L[ℂ] angularWeightedGraphSpace hr₁ :=
  let E := weightedBetaProfileCoordinates hr hr₁
  E.symm.toContinuousLinearMap.comp ((normalizedBetaAtLeft hβ hβ₁ hr hr₁).prod
    ((weightedBetaMarkovCLM hβ hβ₁ hr.le).comp
      ((ContinuousLinearMap.snd ℂ ℂ (weightedBetaDerivativeSpace r)).comp E.toContinuousLinearMap)))

theorem weightedBetaGraphOperator_coordinates {β r : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1)
    (F : angularWeightedGraphSpace hr₁) :
    weightedBetaProfileCoordinates hr hr₁ (weightedBetaGraphOperator hβ hβ₁ hr hr₁ F) =
      (normalizedBetaAtLeft hβ hβ₁ hr hr₁ F,
        weightedBetaMarkovCLM hβ hβ₁ hr.le (weightedBetaProfileCoordinates hr hr₁ F).2) := by
  exact (weightedBetaProfileCoordinates hr hr₁).apply_symm_apply _

/-- The identity plus the normalized beta operator is invertible on the weighted
profile graph. The derivative solves the shifted Markov equation, and the anchor
value is determined by the constant mode. -/
theorem isUnit_one_add_weightedBetaGraphOperator {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) :
    IsUnit ((1 : angularWeightedGraphSpace hr₁ →L[ℂ] angularWeightedGraphSpace hr₁) +
      weightedBetaGraphOperator hβ hβ₁ hr hr₁) := by
  let G := angularWeightedGraphSpace hr₁
  let E := weightedBetaProfileCoordinates hr hr₁
  let B := weightedBetaGraphOperator hβ hβ₁ hr hr₁
  let S := normalizedBetaAtLeft hβ hβ₁ hr hr₁
  let T := weightedBetaMarkovCLM hβ hβ₁ hr.le
  let T₁ : weightedBetaDerivativeSpace r →L[ℂ] weightedBetaDerivativeSpace r := 1 + T
  let B₁ : G →L[ℂ] G := (1 : G →L[ℂ] G) + B
  have hUnit : IsUnit T₁ := isUnit_one_add_weightedBetaMarkovCLM hβ hβ₁ hr hr₁
  have hT : Function.Bijective T₁ :=
    (ContinuousLinearMap.isUnit_iff_bijective (𝕜 := ℂ)
      (E := weightedBetaDerivativeSpace r) (f := T₁)).mp hUnit
  have hAct (F : G) : E (B₁ F) = ((E F).1 + S F, T₁ (E F).2) := by
    change E (F + B F) = _
    rw [map_add, weightedBetaGraphOperator_coordinates hβ hβ₁ hr hr₁ F]
    rfl
  have hConst (c : ℂ) : S (E.symm (c, 0)) = c := normalizedBetaAtLeft_constant hβ hβ₁ hr hr₁ c
  change IsUnit B₁
  apply (ContinuousLinearMap.isUnit_iff_bijective (𝕜 := ℂ)
    (E := angularWeightedGraphSpace hr₁) (f := B₁)).mpr
  refine ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero B₁).mpr
    intro F hF
    have hPair := congrArg E hF
    rw [hAct, map_zero] at hPair
    have hDer : (E F).2 = 0 :=
      hT.1 (by simpa only [Prod.snd_zero, map_zero] using congrArg Prod.snd hPair)
    have hFconst : F = E.symm ((E F).1, 0) := by
      apply E.injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext rfl hDer
    have hS : S F = (E F).1 := by nth_rw 1 [hFconst]; exact hConst _
    have hV : (E F).1 + (E F).1 = 0 := by
      simpa only [Prod.fst_zero, hS] using congrArg Prod.fst hPair
    have hv : (E F).1 = 0 := by linear_combination (1 / 2 : ℂ) * hV
    apply E.injective
    rw [map_zero]
    exact Prod.ext hv hDer
  · intro H
    obtain ⟨D, hD⟩ := hT.2 (E H).2
    let F₀ : G := E.symm (0, D)
    let c := ((E H).1 - S F₀) / 2
    let F := F₀ + E.symm (c, 0)
    have hE : E F = (c, D) := by
      simp [F, F₀]
    refine ⟨F, E.injective ?_⟩
    rw [hAct, hE]
    apply Prod.ext
    · change c + S F = (E H).1
      rw [show S F = S F₀ + c by rw [show F = F₀ + E.symm (c, 0) from rfl, map_add, hConst]]
      unfold c
      ring
    · exact hD


private theorem normalizedBetaGraph_apply_smooth {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) {f d : ℝ → ℂ} (hf : Continuous f) (hd : Continuous d)
    (hDer : ∀ y, HasDerivAt f (d y) y) (x : AngularSegment) :
    (weightedBetaGraphOperator hβ hβ₁ hr hr₁
      ⟨angularC1Pair hr hf hd, angularC1Pair_mem_graph hr hr₁ hf hd hDer⟩).val.1 x =
        (angularBetaDerivativeCoefficient β)⁻¹ * angularBetaOperator β f x := by
  let F : angularWeightedGraphSpace hr₁ :=
    ⟨angularC1Pair hr hf hd, angularC1Pair_mem_graph hr hr₁ hf hd hDer⟩
  let c := angularBetaDerivativeCoefficient β
  let g (y : ℝ) := c⁻¹ * angularBetaOperator β f y
  let t (y : ℝ) := angularBetaTransition β d y
  have hOut (y : ℝ) (hy : y ∈ Icc 0 1) : HasDerivAt g (t y) y := by
    have h := (hasDerivAt_angularBetaOperator_transition hβ hβ₁ hf hd hDer hy).const_mul c⁻¹
    change HasDerivAt g (c⁻¹ * (c * t y)) y at h
    rwa [← mul_assoc, inv_mul_cancel₀ (angularBetaDerivativeCoefficient_ne_zero hβ hβ₁), one_mul] at h
  have hg : ContinuousOn g (Icc 0 1) := fun y hy => (hOut y hy).continuousAt.continuousWithinAt
  have ht : ContinuousOn t (Icc 0 1) := continuousOn_angularBetaTransition hβ hβ₁ hd
  let G : angularWeightedGraphSpace hr₁ :=
    ⟨angularC1PairOnSegment hr hg ht,
      angularC1PairOnSegment_mem_graph hr hr₁ hg ht
        (fun y hy => hOut y (Ioo_subset_Icc_self hy))⟩
  have hB : weightedBetaGraphOperator hβ hβ₁ hr hr₁ F = G := by
    apply (weightedBetaProfileCoordinates hr hr₁).injective
    rw [weightedBetaGraphOperator_coordinates]
    apply Prod.ext
    · rw [weightedBetaProfileCoordinates_fst, normalizedBetaEval_apply]
      change c⁻¹ * angularBetaOperator β (angularContinuousExtend F.val.1) 0 = g 0
      unfold g
      congr 1
      apply angularBetaOperator_congr_on_unit ⟨le_rfl, zero_le_one⟩
      intro y hy
      let Y : AngularSegment := ⟨y, hy⟩
      have hc : clampAngularSegment y = Y := clampAngularSegment_coe Y
      change f (clampAngularSegment y : ℝ) = f y
      rw [hc]
    · let D : AngularContinuousFunctions := ⟨fun y => d (y : ℝ), hd.comp continuous_subtype_val⟩
      have hD : (weightedBetaProfileCoordinates hr hr₁ F).2 = weightedBetaCoordinate hr.le D := by
        apply Subtype.ext
        ext y
        rfl
      apply Subtype.ext
      simp only [hD, weightedBetaMarkovCLM_coordinate hβ hβ₁ hr hr₁,
        weightedBetaProfileCoordinates_snd]
      ext y
      rw [weightedBetaCoordinate_apply]
      change ((angularCenterWeight (y : ℝ) ^ r : ℝ) : ℂ) * angularBetaMarkovCLM hβ hβ₁ D y =
        ((angularCenterWeight (y : ℝ) ^ r : ℝ) : ℂ) * t y
      congr 1
      rw [angularBetaMarkovCLM_apply, ← angularBetaTransition_angularContinuousExtend_eq_integral hβ hβ₁]
      unfold t angularBetaTransition
      apply integral_congr_ae
      filter_upwards [ae_mem_Ioo_betaMeasure β β] with v hv
      apply integral_congr_ae
      filter_upwards [ae_mem_Ioo_betaMeasure (1 - β) (2 * β)] with l hl
      let u := angularBetaArgument (y : ℝ) v l
      let U : AngularSegment :=
        ⟨u, angularBetaArgument_mem_unit y.property (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hl)⟩
      have hU : clampAngularSegment u = U := clampAngularSegment_coe U
      change d (clampAngularSegment u : ℝ) = d u
      rw [hU]
  change (weightedBetaGraphOperator hβ hβ₁ hr hr₁ F).val.1 x = g x
  rw [hB]
  rfl

/-- The reconstructed normalized graph operator has the exact compensated integral value
at every point of the closed segment. -/
theorem weightedBetaGraphOperator_apply {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) (F : angularWeightedGraphSpace hr₁) (x : AngularSegment) :
    (weightedBetaGraphOperator hβ hβ₁ hr hr₁ F).val.1 x =
      (angularBetaDerivativeCoefficient β)⁻¹ *
        angularBetaOperator β (angularContinuousExtend F.val.1) x := by
  let G := angularWeightedGraphSpace hr₁
  let S : Set G := {H | H.val ∈ angularC1Pairs hr}
  have hDense : Dense S := by
    intro H
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hH : H.val ∈ closure (angularC1Pairs hr) := by
      rw [closure_angularC1Pairs_eq_graph hr hr₁]
      exact H.property
    obtain ⟨J, hJ, hDist⟩ := Metric.mem_closure_iff.mp hH ε hε
    have hJ' : J ∈ G := by
      change J ∈ (angularWeightedGraphSpace hr₁ : Set AngularProfilePair)
      rw [← closure_angularC1Pairs_eq_graph hr hr₁]
      exact subset_closure hJ
    exact ⟨⟨J, hJ'⟩, hJ, hDist⟩
  let L := (angularProfileValueEval x).comp (G.subtypeL.comp (weightedBetaGraphOperator hβ hβ₁ hr hr₁))
  let R := normalizedBetaEval hβ hβ₁ hr hr₁ x
  change L F = R F
  refine closure_minimal (t := {H : G | L H = R H}) ?_
    (isClosed_eq L.continuous R.continuous) (hDense F)
  rintro ⟨H, hH⟩ hSmooth
  obtain ⟨f, d, hf, hd, hDer, rfl⟩ := hSmooth
  change (weightedBetaGraphOperator hβ hβ₁ hr hr₁ ⟨angularC1Pair hr hf hd, hH⟩).val.1 x =
    normalizedBetaEval hβ hβ₁ hr hr₁ x ⟨angularC1Pair hr hf hd, hH⟩
  rw [normalizedBetaGraph_apply_smooth hβ hβ₁ hr hr₁ hf hd hDer x, normalizedBetaEval_apply]
  congr 1
  apply angularBetaOperator_congr_on_unit x.property
  intro y hy
  let Y : AngularSegment := ⟨y, hy⟩
  have hc : clampAngularSegment y = Y := clampAngularSegment_coe Y
  change f y = f (clampAngularSegment y : ℝ)
  rw [hc]

end LevyProbe
