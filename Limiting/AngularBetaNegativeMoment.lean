module

public import Limiting.AngularBetaMomentRegions

/-! The full transition negative moment, with room in the exponent for weighted smoothing. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace LevyProbe

private theorem restrict_Ioo_split_at_two {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (volume : Measure ℝ).restrict (Ioo 0 1) =
      (volume.restrict (Ioo 0 a) + volume.restrict (Ioo a b)) + volume.restrict (Ioo b 1) := by
  simp_rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  rw [← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc ha hab,
    ← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc (ha.trans hab) hb]

/-- The noncentral beta negative moment gains every power below its radial shape `2β`. -/
theorem exists_centeredBetaNegativeMoment_bound {β r k : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) (hk : k ≤ r) (hkβ : k < 2 * β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ}, 0 < |c| → |c| ≤ 1 →
      let ν := (volume : Measure ℝ).restrict (Ioo 0 1)
      Integrable (centeredBetaMomentKernel β r c) (ν.prod ν) ∧
        (∫ x, centeredBetaMomentKernel β r c x ∂ν.prod ν) ≤ C * |c| ^ (-(r - k)) := by
  let V := ∫ v in Ioo (0 : ℝ) 1, angularBetaWeight β β v
  let A := (2 : ℝ) ^ r * (3 / 4 : ℝ) ^ (-β) * (1 / 4 : ℝ) ^ (2 * β) / (2 * β) * V
  let B := ((1 / 4 : ℝ) ^ (-β) * (4 : ℝ) ^ |2 * β - 1|) *
    (4 * (2 : ℝ) ^ r + (1 / 8 : ℝ) ^ (-r) * (2 * (4 : ℝ) ^ (1 - r) / (1 - r))) * V
  let D := (2 : ℝ) ^ (-r) * (3 / 4 : ℝ) ^ (-(r - k)) *
    (((1 / 8 : ℝ) ^ (β - 1)) ^ 2 * (2 / (1 - r)) + (1 / 8 : ℝ) ^ (-r) * V) *
    (∫ R in Ioo (0 : ℝ) 1, angularBetaWeight (2 * β - k) (1 - β) R)
  let C := A + B + D + 1
  have hV : 0 ≤ V := setIntegral_nonneg measurableSet_Ioo fun _ hv => angularBetaWeight_nonneg hv
  have hR : 0 ≤ ∫ R in Ioo (0 : ℝ) 1, angularBetaWeight (2 * β - k) (1 - β) R :=
    setIntegral_nonneg measurableSet_Ioo fun _ hR => angularBetaWeight_nonneg hR
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro c hc hc₁
  dsimp only
  let a := |c| / 4
  let b := min (4 * |c|) (3 / 4)
  let F := centeredBetaMomentKernel β r c
  let ν := (volume : Measure ℝ).restrict (Ioo 0 1)
  let μA := (volume.restrict (Ioo 0 a)).prod ν
  let μB := (volume.restrict (Ioo a b)).prod ν
  let μD := (volume.restrict (Ioo b 1)).prod ν
  have hab : a ≤ b := le_min (by unfold a; linarith) (by unfold a; linarith)
  have hEq : ν.prod ν = (μA + μB) + μD := by
    unfold μA μB μD
    have hSplit := restrict_Ioo_split_at_two (by positivity : 0 ≤ a) hab ((min_le_right _ _).trans (by norm_num))
    calc
      _ = ((volume.restrict (Ioo 0 a) + volume.restrict (Ioo a b)) + volume.restrict (Ioo b 1)).prod ν :=
        congrArg (fun w => w.prod ν) hSplit
      _ = _ := by rw [Measure.add_prod, Measure.add_prod]
  obtain ⟨hIA, hBA⟩ := centeredBetaNegativeMoment_small hβ hβ₁ hr hc hc₁
  obtain ⟨hIB, hBB⟩ := centeredBetaNegativeMoment_comparable hβ hβ₁ hr hr₁ hc hc₁
  obtain ⟨hID, hBD⟩ := centeredBetaNegativeMoment_large hβ hβ₁ hr hr₁ hk hkβ hc hc₁
  change Integrable F (ν.prod ν) ∧ (∫ t, F t ∂ν.prod ν) ≤ _
  rw [hEq]
  refine ⟨(hIA.add_measure hIB).add_measure hID, ?_⟩
  rw [integral_add_measure (hIA.add_measure hIB) hID, integral_add_measure hIA hIB]
  have hδ := Real.rpow_le_rpow_of_exponent_ge hc hc₁ (show -(r - k) ≤ 2 * β - r by linarith)
  have hA' : (∫ t, F t ∂μA) ≤ A * |c| ^ (-(r - k)) := hBA.trans (mul_le_mul_of_nonneg_left hδ hA)
  have hB' : (∫ t, F t ∂μB) ≤ B * |c| ^ (-(r - k)) := hBB.trans (mul_le_mul_of_nonneg_left hδ hB)
  have hD' : (∫ t, F t ∂μD) ≤ D * |c| ^ (-(r - k)) := hBD
  calc
    _ ≤ A * |c| ^ (-(r - k)) + B * |c| ^ (-(r - k)) + D * |c| ^ (-(r - k)) :=
      add_le_add (add_le_add hA' hB') hD'
    _ ≤ _ := by unfold C; nlinarith [Real.rpow_nonneg (abs_nonneg c) (-(r - k))]

/-- At the center, the singular radial and angular factors separate. -/
theorem integrable_centeredBetaMomentKernel_zero {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) (hrβ : r < 2 * β) :
    let ν := (volume : Measure ℝ).restrict (Ioo 0 1)
    Integrable (centeredBetaMomentKernel β r 0) (ν.prod ν) := by
  dsimp only
  let ν := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hR := integrableOn_angularBetaWeight_times_neg_rpow (a := 2 * β) (b := 1 - β) (m := r)
    (sub_pos.mpr hrβ) (sub_pos.mpr hβ₁)
  have hV := (integrableOn_betaWeight_mul_centeredBetaArgument hβ hβ₁ hr hr₁ (R := 1) (c := 0)
    zero_lt_one (by norm_num)).1
  have hV' : IntegrableOn (fun v => angularBetaWeight β β v * |2 * v - 1| ^ (-r)) (Ioo (0 : ℝ) 1) := by
    simpa [centeredBetaArgument] using hV
  have hI := hR.mul_prod hV'
  have hAE : ∀ᵐ p : ℝ × ℝ ∂ν.prod ν, 0 < p.1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).mpr
      ((ae_restrict_mem measurableSet_Ioo).mono fun R hR => ae_of_all _ fun _ => hR.1)
  refine hI.congr ?_
  filter_upwards [hAE] with p hp
  unfold centeredBetaMomentKernel centeredBetaArgument
  rw [mul_zero, add_zero, abs_mul, abs_of_pos hp, Real.mul_rpow hp.le (abs_nonneg _)]
  ring

end LevyProbe
