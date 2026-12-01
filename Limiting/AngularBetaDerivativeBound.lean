module

public import Limiting.AngularBetaDerivative
public import Limiting.AngularBetaNegativeMoment

/-! The differentiated angular operator is bounded in the original weighted norm. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Real

namespace LevyProbe

/-- The transition argument with the radial beta coordinate `R = 1 - l`. -/
def angularBetaRadialArgument (x R v : ℝ) : ℝ := R * v + (1 - R) * (1 - x)

theorem angularBetaRadialArgument_mem {x R v : ℝ} (hx : x ∈ Icc 0 1) (hR : R ∈ Ioo 0 1)
    (hv : v ∈ Ioo 0 1) : angularBetaRadialArgument x R v ∈ Icc 0 1 := by
  have hT : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
  have h := (convex_Icc (0 : ℝ) 1) (Ioo_subset_Icc_self hv) hT hR.1.le
    (sub_nonneg.mpr hR.2.le) (by ring : R + (1 - R) = 1)
  simpa [angularBetaRadialArgument, smul_eq_mul] using h

theorem angularCenterWeight_angularBetaRadialArgument (x R v : ℝ) :
    angularCenterWeight (angularBetaRadialArgument x R v) = |centeredBetaArgument (1 - 2 * x) R v| := by
  unfold angularCenterWeight angularBetaRadialArgument centeredBetaArgument
  congr 1
  ring

/-- The joint beta-density kernel before normalizing the transition. -/
def angularBetaDerivativeKernel (β : ℝ) (d : ℝ → ℂ) (x : ℝ) (p : ℝ × ℝ) : ℂ :=
  (angularBetaWeight (2 * β) (1 - β) p.1 * angularBetaWeight β β p.2 : ℝ) •
    d (angularBetaRadialArgument x p.1 p.2)

theorem angularBetaTransition_eq_integral_kernel {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (d : ℝ → ℂ) (x : ℝ)
    (hI : Integrable (angularBetaDerivativeKernel β d x)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 1)))) :
    angularBetaTransition β d x = ((beta β β * beta (2 * β) (1 - β))⁻¹ : ℝ) •
      ∫ p, angularBetaDerivativeKernel β d x p
        ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 1)) := by
  have h₂β : 0 < 2 * β := by positivity
  have hβ' : 0 < 1 - β := sub_pos.mpr hβ₁
  have hR (v : ℝ) : (∫ l, d (angularBetaArgument x v l) ∂betaMeasure (1 - β) (2 * β)) =
      ∫ R, d (angularBetaRadialArgument x R v) ∂betaMeasure (2 * β) (1 - β) := by
    rw [← integral_betaMeasure_one_sub hβ' h₂β (fun R => d (angularBetaRadialArgument x R v))]
    congr 1
    funext l
    simp [angularBetaArgument, angularBetaRadialArgument]
  let B := (beta (2 * β) (1 - β))⁻¹
  let V := angularBetaWeight β β
  let L (v : ℝ) := ∫ R in Ioo (0 : ℝ) 1, angularBetaWeight (2 * β) (1 - β) R •
    d (angularBetaRadialArgument x R v)
  unfold angularBetaTransition
  simp_rw [hR, integral_betaMeasure_eq_angularBetaWeight h₂β hβ']
  rw [integral_betaMeasure_eq_angularBetaWeight hβ hβ, integral_prod_symm _ hI, mul_inv]
  change (beta β β)⁻¹ • (∫ v in Ioo (0 : ℝ) 1, V v • (B • L v)) =
    ((beta β β)⁻¹ * B) • ∫ v in Ioo (0 : ℝ) 1,
      ∫ R in Ioo (0 : ℝ) 1, angularBetaDerivativeKernel β d x (R, v)
  have hComm (v : ℝ) : V v • (B • L v) = B • (V v • L v) := smul_comm _ _ _
  simp_rw [hComm, integral_smul, smul_smul]
  apply congrArg (fun w : ℂ => ((beta β β)⁻¹ * B) • w)
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  dsimp only
  rw [← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro R hR'
  simp only [angularBetaDerivativeKernel, smul_smul]
  congr 1
  ring

private theorem centeredBetaArgument_ae_ne_zero (c : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 1)),
      centeredBetaArgument c p.1 p.2 ≠ 0 := by
  have hM : Measurable (fun p : ℝ × ℝ => centeredBetaArgument c p.1 p.2) := by
    unfold centeredBetaArgument
    fun_prop
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_singleton (0 : ℝ)).preimage hM).compl).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with R hR
  filter_upwards [Measure.ae_ne (volume.restrict (Ioo (0 : ℝ) 1))
    ((R - (1 - R) * c) / (2 * R))] with v hv hZ
  apply hv
  have hRpos : 0 < R := hR.1
  apply (eq_div_iff (by positivity : 2 * R ≠ 0)).mpr
  change R * (2 * v - 1) + (1 - R) * c = 0 at hZ
  nlinarith

private theorem norm_angularBetaTransition_le_of_integrableMoment {β r M x : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) {d : ℝ → ℂ} (hd : Measurable d) (_hM : 0 ≤ M)
    (hD : ∀ x ∈ Icc 0 1, ‖(angularCenterWeight x ^ r : ℝ) • d x‖ ≤ M) (hx : x ∈ Icc 0 1)
    (hGI : Integrable (centeredBetaMomentKernel β r (1 - 2 * x))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 1)))) :
    ‖angularBetaTransition β d x‖ ≤ (beta β β * beta (2 * β) (1 - β))⁻¹ *
      (M * ∫ p, centeredBetaMomentKernel β r (1 - 2 * x) p
        ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 1))) := by
  let c := 1 - 2 * x
  let ν := (volume : Measure ℝ).restrict (Ioo 0 1)
  let F := angularBetaDerivativeKernel β d x
  let G := centeredBetaMomentKernel β r c
  have hβ' : 0 < 1 - β := sub_pos.mpr hβ₁
  have h₂β : 0 < 2 * β := by positivity
  let b := (beta β β * beta (2 * β) (1 - β))⁻¹
  have hb : 0 < b := inv_pos.mpr (mul_pos (beta_pos hβ hβ) (beta_pos h₂β hβ'))
  have hF : Measurable F := by
    have h₁ := measurable_angularBetaWeight (2 * β) (1 - β)
    have h₂ := measurable_angularBetaWeight β β
    unfold F angularBetaDerivativeKernel angularBetaRadialArgument
    fun_prop
  have hAE : ∀ᵐ p : ℝ × ℝ ∂ν.prod ν, p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      ((ae_restrict_mem measurableSet_Ioo).mono fun R hR =>
        (ae_restrict_mem measurableSet_Ioo).mono fun v hv => ⟨hR, hv⟩)
  have hCap : ∀ᵐ p ∂ν.prod ν, ‖F p‖ ≤ M * G p := by
    filter_upwards [hAE, centeredBetaArgument_ae_ne_zero c] with p hp hp₀
    let u := angularBetaRadialArgument x p.1 p.2
    have hu := angularBetaRadialArgument_mem hx hp.1 hp.2
    have hq : 0 < angularCenterWeight u := by
      rw [angularCenterWeight_angularBetaRadialArgument]
      exact abs_pos.mpr hp₀
    have hDP := hD u hu
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)] at hDP
    have hD' : ‖d u‖ ≤ M * (angularCenterWeight u) ^ (-r) := by
      rw [Real.rpow_neg hq.le, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hq _)).mpr (by rwa [mul_comm])
    unfold F G angularBetaDerivativeKernel centeredBetaMomentKernel
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (angularBetaWeight_nonneg hp.1) (angularBetaWeight_nonneg hp.2))]
    rw [angularCenterWeight_angularBetaRadialArgument] at hD'
    exact (mul_le_mul_of_nonneg_left hD' (mul_nonneg (angularBetaWeight_nonneg hp.1)
      (angularBetaWeight_nonneg hp.2))).trans_eq (by ring)
  have hFInt : Integrable F (ν.prod ν) := (hGI.const_mul M).mono' hF.aestronglyMeasurable hCap
  have hBound : ‖∫ p, F p ∂ν.prod ν‖ ≤ M * ∫ p, G p ∂ν.prod ν := by
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hFInt.norm (hGI.const_mul M) hCap)
  rw [angularBetaTransition_eq_integral_kernel hβ hβ₁ d x hFInt, norm_smul, Real.norm_of_nonneg hb.le]
  exact mul_le_mul_of_nonneg_left hBound hb.le

/-- The beta transition gains any strictly subcritical amount of radial integrability. -/
theorem exists_norm_weighted_angularBetaTransition_gain {β r k q : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1)
    (hkr : k ≤ r) (hkβ : k < 2 * β) (hq : r - k ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ → ℂ}, Measurable d → ∀ {M : ℝ}, 0 ≤ M →
      (∀ x ∈ Icc 0 1, ‖(angularCenterWeight x ^ r : ℝ) • d x‖ ≤ M) → ∀ x ∈ Icc 0 1,
      ‖(angularCenterWeight x ^ q : ℝ) • angularBetaTransition β d x‖ ≤ C * M := by
  obtain ⟨B, hB, hMoment⟩ := exists_centeredBetaNegativeMoment_bound hβ hβ₁ hr hr₁ hkr hkβ
  let ν := (volume : Measure ℝ).restrict (Ioo 0 1)
  let I₀ := ∫ p, centeredBetaMomentKernel β r 0 p ∂ν.prod ν
  let b := (beta β β * beta (2 * β) (1 - β))⁻¹
  let C := b * (B + |I₀|)
  have hb : 0 < b := inv_pos.mpr (mul_pos (beta_pos hβ hβ) (beta_pos (by positivity) (sub_pos.mpr hβ₁)))
  have hC : 0 < C := mul_pos hb (add_pos_of_pos_of_nonneg hB (abs_nonneg _))
  have hBC : b * B ≤ C := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hb.le
  refine ⟨C, hC, ?_⟩
  intro d hd M hM hD x hx
  let δ := angularCenterWeight x
  let c := 1 - 2 * x
  have hδ : δ = |c| := by unfold δ c angularCenterWeight; rw [show 2 * x - 1 = -(1 - 2 * x) by ring, abs_neg]
  have hδ₁ : δ ≤ 1 := angularCenterWeight_le_one hx
  by_cases hδ0 : δ = 0
  · by_cases hq0 : q = 0
    · have hrβ : r < 2 * β := by linarith
      have hC₀ : c = 0 := abs_eq_zero.mp (hδ.symm.trans hδ0)
      have hI := integrable_centeredBetaMomentKernel_zero hβ hβ₁ hr hr₁ hrβ
      have hG : Integrable (centeredBetaMomentKernel β r c) (ν.prod ν) := by rwa [hC₀]
      rw [hq0, Real.rpow_zero, one_smul]
      have h := norm_angularBetaTransition_le_of_integrableMoment hβ hβ₁ hd hM hD hx hG
      change _ ≤ b * (M * ∫ p, centeredBetaMomentKernel β r c p ∂ν.prod ν) at h
      rw [hC₀] at h
      have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self I₀) hM) hb.le
      refine (h.trans h').trans ?_
      unfold C
      nlinarith [mul_nonneg (mul_nonneg hb.le hB.le) hM]
    · simp [show angularCenterWeight x = 0 from hδ0, Real.zero_rpow hq0, mul_nonneg hC.le hM]
  have hδp : 0 < δ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hδ0)
  obtain ⟨hGI, hG⟩ := hMoment (c := c) (hδ ▸ hδp) (hδ ▸ hδ₁)
  have hBound := norm_angularBetaTransition_le_of_integrableMoment hβ hβ₁ hd hM hD hx hGI
  have hBnd : ‖angularBetaTransition β d x‖ ≤ b * (M * (B * δ ^ (-(r - k)))) :=
    hBound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by rwa [hδ]) hM) hb.le)
  have hPow : δ ^ q * δ ^ (-(r - k)) ≤ 1 := by
    rw [← Real.rpow_add hδp]
    exact Real.rpow_le_one hδp.le hδ₁ (by linarith)
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hδp.le _)]
  calc
    _ ≤ δ ^ q * (b * (M * (B * δ ^ (-(r - k))))) :=
      mul_le_mul_of_nonneg_left hBnd (Real.rpow_nonneg hδp.le _)
    _ = (δ ^ q * δ ^ (-(r - k))) * ((b * B) * M) := by ring
    _ ≤ (b * B) * M := mul_le_of_le_one_left (by positivity) hPow
    _ ≤ _ := mul_le_mul_of_nonneg_right hBC hM

/-- A weighted derivative bound is propagated by the beta transition at the original exponent. -/
theorem exists_norm_weighted_angularBetaTransition_le {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ → ℂ}, Measurable d → ∀ {M : ℝ}, 0 ≤ M →
      (∀ x ∈ Icc 0 1, ‖(angularCenterWeight x ^ r : ℝ) • d x‖ ≤ M) → ∀ x ∈ Icc 0 1,
      ‖(angularCenterWeight x ^ r : ℝ) • angularBetaTransition β d x‖ ≤ C * M :=
  exists_norm_weighted_angularBetaTransition_gain (k := min β r) hβ hβ₁ hr hr₁
    (min_le_right _ _) ((min_le_left _ _).trans_lt (by linarith))
    (sub_le_self _ (le_min hβ.le hr.le))

end LevyProbe
