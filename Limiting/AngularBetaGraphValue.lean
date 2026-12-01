module

public import Limiting.AngularBetaPathBound
public import Limiting.AngularBetaValue

/-! A bounded value operator on the weighted angular graph. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The normalized beta value uses only arguments in the closed unit segment. -/
theorem angularBetaOperator_congr_on_unit {β x : ℝ} (hx : x ∈ Icc 0 1)
    {F G : ℝ → ℂ} (hEq : EqOn F G (Icc 0 1)) : angularBetaOperator β F x = angularBetaOperator β G x := by
  unfold angularBetaOperator angularBetaIncrement
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  dsimp only
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro l hl
  dsimp only
  have hv' : v ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hv
  have hY := angularBetaArgument_mem_unit hx hv' (Ioo_subset_Icc_self hl)
  rw [hEq hv',hEq hY]

/-- The value and compensation cap for a member of the weighted graph. -/
theorem angularBetaValueBounds_of_weightedGraph {β r x : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) (hx : x ∈ Icc 0 1)
    (F : AngularProfilePair) (hF : F ∈ angularWeightedGraphSpace hr₁) :
    let K (v : ℝ) := F.1 (clampAngularSegment v)
    let m := ∫ v in Ioo (0:ℝ) 1, angularBetaWeight β β v
    AngularBetaValueBounds β x ‖F‖ (‖F‖*(angularBetaPathCap β r+8*m)) K := by
  intro K m
  let W := angularBetaWeight β β
  let P := angularBetaPathCap β r
  have hK : Continuous K := F.1.continuous.comp continuous_clampAngularSegment
  have hCap (v : ℝ) : ‖K v‖ ≤ ‖F‖ := (F.1.norm_coe_le_norm _).trans (le_max_left _ _)
  have hm : 0 ≤ m := setIntegral_nonneg measurableSet_Ioo fun _ hv => angularBetaWeight_nonneg hv
  have hP : 0 ≤ P := angularBetaPathCap_nonneg hr₁
  refine ⟨hK.measurable,hCap,fun l hl => ?_⟩
  by_cases hL : l ≤ 1/4
  · have h := integral_betaWeight_mul_norm_profile_sub_le hβ hβ₁ hr hr₁ F hF hx ⟨hl.1.le,hL⟩
    refine h.trans ?_
    change ‖F‖*(P*l) ≤ (‖F‖*(P+8*m))*l
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) hm)) (norm_nonneg _)) hl.1.le
  · let Y (v : ℝ) := angularBetaArgument x v l
    let b (v : ℝ) := W v*‖K v-K (Y v)‖
    have hY : Continuous Y := by unfold Y angularBetaArgument; fun_prop
    have hWI : IntegrableOn W (Ioo (0:ℝ) 1) := integrableOn_angularBetaWeight hβ hβ
    have hM : Measurable b := (measurable_angularBetaWeight β β).mul (hK.sub (hK.comp hY)).norm.measurable
    have hB : ∀ᵐ v ∂volume.restrict (Ioo (0:ℝ) 1), b v ≤ (2*‖F‖)*W v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [mul_comm (2*‖F‖)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        ((add_le_add (hCap _) (hCap _)).trans_eq (by ring))) (angularBetaWeight_nonneg hv)
    have hI : IntegrableOn b (Ioo (0:ℝ) 1) := by
      refine (hWI.const_mul (2*‖F‖)).mono' hM.aestronglyMeasurable ?_
      filter_upwards [hB,ae_restrict_mem measurableSet_Ioo] with v hv hv'
      have hb : 0 ≤ b v := mul_nonneg (angularBetaWeight_nonneg hv') (norm_nonneg _)
      rw [Real.norm_of_nonneg hb]
      exact hv
    calc
      _ ≤ ∫ v in Ioo (0:ℝ) 1, (2*‖F‖)*W v := integral_mono_ae hI (hWI.const_mul _) hB
      _ = (2*‖F‖)*m := integral_const_mul _ _
      _ ≤ (8*‖F‖*m)*l := by
        have h := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hL))
          (show 0 ≤ 8*‖F‖*m from by positivity)
        linarith
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (norm_nonneg F) hP) hl.1.le]

/-- A common bound for the value of the beta operator on the weighted graph. -/
theorem exists_norm_angularBetaOperator_le_of_weightedGraph {β r : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ), x ∈ Icc 0 1 → ∀ (F : AngularProfilePair),
      F ∈ angularWeightedGraphSpace hr₁ → ∀ K : ℝ → ℂ,
      EqOn K (fun v => F.1 (clampAngularSegment v)) (Icc 0 1) → ‖angularBetaOperator β K x‖ ≤ C*‖F‖ := by
  let m := ∫ v in Ioo (0:ℝ) 1, angularBetaWeight β β v
  let k := ∫ l in Ioo (0:ℝ) 1, angularBetaWeight (1-β) β l
  let Γ := ‖((Real.Gamma β : ℂ)^2)⁻¹‖
  let P := angularBetaPathCap β r
  have hm : 0 ≤ m := setIntegral_nonneg measurableSet_Ioo fun _ hv => angularBetaWeight_nonneg hv
  have hk : 0 ≤ k := setIntegral_nonneg measurableSet_Ioo fun _ hl => angularBetaWeight_nonneg hl
  have hΓ : 0 ≤ Γ := norm_nonneg _
  have hP : 0 ≤ P := angularBetaPathCap_nonneg hr₁
  refine ⟨Γ*((P+9*m)*k),by positivity,?_⟩
  intro x hx F hF K hEq
  rw [angularBetaOperator_congr_on_unit hx hEq]
  have h := norm_angularBetaOperator_le_of_valueBounds hβ hβ₁
    (angularBetaValueBounds_of_weightedGraph hβ hβ₁ hr hr₁ hx F hF)
  exact h.trans_eq (by change Γ*((‖F‖*(P+8*m)+‖F‖*m)*k) = _; ring)

/-- Subtraction commutes with the beta operator for two profiles on the weighted graph. -/
theorem angularBetaOperator_sub_of_weightedGraph {β r x : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) (hx : x ∈ Icc 0 1)
    (F G : AngularProfilePair) (hF : F ∈ angularWeightedGraphSpace hr₁) (hG : G ∈ angularWeightedGraphSpace hr₁)
    (K L : ℝ → ℂ) (hK : EqOn K (fun v => F.1 (clampAngularSegment v)) (Icc 0 1))
    (hL : EqOn L (fun v => G.1 (clampAngularSegment v)) (Icc 0 1)) :
    angularBetaOperator β (fun v => K v-L v) x = angularBetaOperator β K x-angularBetaOperator β L x := by
  have hD : EqOn (fun v => K v-L v)
      (fun v => F.1 (clampAngularSegment v)-G.1 (clampAngularSegment v)) (Icc 0 1) := by
    intro v hv
    change K v-L v = F.1 (clampAngularSegment v)-G.1 (clampAngularSegment v)
    rw [hK hv,hL hv]
  rw [angularBetaOperator_congr_on_unit hx hD,angularBetaOperator_congr_on_unit hx hK,
    angularBetaOperator_congr_on_unit hx hL]
  exact angularBetaOperator_sub_of_valueBounds hβ hβ₁
    (angularBetaValueBounds_of_weightedGraph hβ hβ₁ hr hr₁ hx F hF)
    (angularBetaValueBounds_of_weightedGraph hβ hβ₁ hr hr₁ hx G hG)

end LevyProbe
