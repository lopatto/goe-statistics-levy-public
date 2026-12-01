module

public import Limiting.WeightedBetaUpsilonFactor
import Limiting.DampedMomentLinearRegularity

/-! The displacement of the constant angular seed under a small spectral perturbation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate Real

namespace LevyProbe

private theorem weightedBetaGraphOperator_constant {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) (c : ℂ) :
    weightedBetaGraphOperator hβ hβ₁ hr hr₁ (weightedBetaGraphConstant hr hr₁ c) =
      weightedBetaGraphConstant hr hr₁ c := by
  let F := weightedBetaGraphConstant hr hr₁ c
  let B := weightedBetaGraphOperator hβ hβ₁ hr hr₁
  have hc : angularBetaDerivativeCoefficient β ≠ 0 := by
    rw [angularBetaDerivativeCoefficient_seed_sq hβ hβ₁]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (angularZeroSeedValue_pos hβ hβ₁).ne')
  apply Subtype.ext
  apply AngularProfileCompatible.ext_value
    ((mem_angularWeightedGraphSpace_iff hr₁ _).1 (B F).property).1
    ((mem_angularWeightedGraphSpace_iff hr₁ _).1 F.property).1
  ext x
  rw [weightedBetaGraphOperator_apply]
  rw [weightedBetaGraphConstant_coe]
  have hVal : angularContinuousExtend (ContinuousMap.const AngularSegment c) = fun _ => c := rfl
  rw [hVal, ContinuousMap.const_apply]
  have hScale := angularBetaOperator_scale β (fun _ => (1 : ℂ)) c x
  simp only [mul_one] at hScale
  rw [hScale]
  have hOne : angularBetaOperator β (fun _ => 1) x = angularBetaDerivativeCoefficient β :=
    angularBetaOperator_one hβ hβ₁ x.property
  rw [hOne]
  calc
    _ = c * ((angularBetaDerivativeCoefficient β)⁻¹ * angularBetaDerivativeCoefficient β) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hc, mul_one]

private theorem norm_angularLinearRate_le_weightedBeta (h : ℂ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖angularLinearRate h x‖ ≤ ‖h‖ := by
  unfold angularLinearRate angularPairing normalizedAngularDirection
  change ‖h * (x : ℂ) + conj h * ((1 - x : ℝ) : ℂ)‖ ≤ _
  calc
    _ ≤ ‖h * (x : ℂ)‖ + ‖conj h * ((1 - x : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖h‖ := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hx.1,
        Complex.norm_of_nonneg (sub_nonneg.mpr hx.2), Complex.norm_conj]
      ring

private theorem norm_smoothAngularRadialProfile_constant_sub_le {β r q : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℂ} (hh : 0 ≤ h.re),
      ‖smoothAngularRadialProfile (H := fun _ => (q : ℂ)) (d := fun _ => 0)
          hβ hr hq hh continuous_const continuous_const (fun x => hasDerivAt_const x _) -
        (ContinuousMap.const AngularSegment (q : ℂ)⁻¹, 0)‖ ≤ C * ‖h‖ := by
  let A := ∫ t in Ioi (0 : ℝ), t ^ β * Real.exp (-(q * t ^ β))
  let D := ∫ t in Ioi (0 : ℝ), t ^ ((β + 1) - 1) * Real.exp (-(q * t ^ β))
  have hNonneg (s : ℝ) : 0 ≤ ∫ t in Ioi (0 : ℝ), t ^ s * Real.exp (-(q * t ^ β)) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  have hA : 0 ≤ A := hNonneg β
  have hD : 0 ≤ D := hNonneg (β + 1 - 1)
  let C := max (β * A) (β * 2 * D)
  have hC : 0 ≤ C := (mul_nonneg hβ.le hA).trans (le_max_left _ _)
  refine ⟨C, hC, fun {h} hh => ?_⟩
  let R := smoothAngularRadialProfile (H := fun _ => (q : ℂ)) (d := fun _ => 0)
    hβ hr hq hh continuous_const continuous_const (fun x => hasDerivAt_const x _)
  let Z : AngularProfilePair := (ContinuousMap.const AngularSegment (q : ℂ)⁻¹, 0)
  change max ‖(R - Z).1‖ ‖(R - Z).2‖ ≤ C * ‖h‖
  apply max_le
  · refine (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg _))).2 fun x => ?_
    let b := angularLinearRate h (x : ℝ)
    have hb : 0 ≤ b.re := by unfold b angularLinearRate; rwa [re_angularPairing_normalizedAngularDirection]
    have hq' : q ≤ (q : ℂ).re := by simp
    change ‖angularSmoothRadial β q h (fun _ => (q : ℂ)) x - (q : ℂ)⁻¹‖ ≤ _
    have hZero := angularRadialLayer_zero hβ (A := (q : ℂ)) (by simpa using hq)
    rw [← hZero, angularSmoothRadial, angularPositiveRate_eq hq', angularRadialLayer,
      angularRadialLayer, ← mul_sub, norm_mul, Complex.norm_of_nonneg hβ.le]
    have hw := norm_dampedMomentIntegral_sub_linear_le hβ hβ hq
      (h := b) (k := 0) hb (by simp) hq'
    rw [sub_zero] at hw
    change ‖dampedMomentIntegral β β b (q : ℂ) - dampedMomentIntegral β β 0 (q : ℂ)‖ ≤ A * ‖b‖ at hw
    calc
      _ ≤ β * (A * ‖b‖) := mul_le_mul_of_nonneg_left hw hβ.le
      _ = (β * A) * ‖b‖ := by ring
      _ ≤ _ := mul_le_mul (le_max_left _ _) (norm_angularLinearRate_le_weightedBeta h x.property)
        (norm_nonneg _) hC
  · refine (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg _))).2 fun x => ?_
    let b := angularLinearRate h (x : ℝ)
    let w := angularCenterWeight (x : ℝ) ^ r
    have hw₀ : 0 ≤ w := Real.rpow_nonneg (abs_nonneg _) _
    have hw₁ : w ≤ 1 := Real.rpow_le_one (abs_nonneg _) (angularCenterWeight_le_one x.property) hr.le
    have hb : 0 ≤ b.re := by unfold b angularLinearRate; rwa [re_angularPairing_normalizedAngularDirection]
    have hq' : q ≤ (q : ℂ).re := by simp
    have hs : ‖h - conj h‖ ≤ 2 * ‖h‖ := by
      calc
        _ ≤ ‖h‖ + ‖conj h‖ := norm_sub_le _ _
        _ = _ := by rw [Complex.norm_conj]; ring
    have hInt : ‖dampedMomentIntegral β (β + 1) b (q : ℂ)‖ ≤ D :=
      norm_dampedMomentIntegral_le_fractional hβ (by positivity) hq hb hq'
    change ‖(w : ℂ) * angularSmoothRadialDerivative β q h (fun _ => (q : ℂ)) (fun _ => 0) x - 0‖ ≤ _
    rw [sub_zero, angularSmoothRadialDerivative, angularPositiveRate_eq hq', angularPositiveRateDerivative_eq hq']
    simp only [zero_mul, sub_zero, norm_mul, norm_neg, Complex.norm_of_nonneg hw₀,
      Complex.norm_of_nonneg hβ.le]
    calc
      _ ≤ 1 * (β * ((2 * ‖h‖) * D)) := mul_le_mul hw₁
        (mul_le_mul_of_nonneg_left (mul_le_mul hs hInt (norm_nonneg _) (by positivity)) hβ.le)
        (by positivity) zero_le_one
      _ = (β * 2 * D) * ‖h‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- The exact angular seed is displaced by at most a constant times the spectral
parameter, in the original weighted profile graph norm. -/
theorem exists_norm_weightedBetaGraphUpsilon_seed_sub_le {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) {U : ℂ → AngularProfilePair → AngularProfilePair}
    (hU : IsWeightedAngularUpsilon β hr₁ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im →
      let Ω := weightedBetaGraphConstant hr hr₁ (angularZeroSeedValue β : ℂ)
      ‖weightedBetaGraphUpsilon hr₁ U z Ω - Ω‖ ≤ C * ‖z‖ := by
  let q := angularZeroSeedValue β
  let c := angularBetaDerivativeCoefficient β
  let B := weightedBetaGraphOperator hβ hβ₁ hr hr₁
  let L := c • B
  let Z := weightedBetaGraphConstant hr hr₁ (q : ℂ)⁻¹
  have hq : 0 < q := angularZeroSeedValue_pos hβ hβ₁
  have hq₀ : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hCq : c * (q : ℂ)⁻¹ = q := by
    unfold c q
    rw [angularBetaDerivativeCoefficient_seed_sq hβ hβ₁, pow_two, mul_assoc,
      mul_inv_cancel₀ hq₀, mul_one]
  obtain ⟨C, hC, hBound⟩ := norm_smoothAngularRadialProfile_constant_sub_le hβ hr hq
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, fun z hz => ?_⟩
  let h := -Complex.I * z
  have hh : 0 ≤ h.re := negI_mul_re_nonneg_weightedBeta hz.le
  let R : angularWeightedGraphSpace hr₁ :=
    ⟨smoothAngularRadialProfile (H := fun _ => (q : ℂ)) (d := fun _ => 0)
        hβ hr hq hh continuous_const continuous_const (fun x => hasDerivAt_const x _),
      smoothAngularRadialProfile_mem_graph hβ hr hr₁ hq hh continuous_const continuous_const
        (fun x => hasDerivAt_const x _)⟩
  intro Ω
  have hΩ : Ω =
      ⟨angularC1Pair hr (f := fun _ => (q : ℂ)) (d := fun _ => 0) continuous_const continuous_const,
        angularC1Pair_mem_graph hr hr₁ continuous_const continuous_const
          (fun x => hasDerivAt_const x _)⟩ := by
    apply Subtype.ext
    change (weightedBetaGraphConstant hr hr₁ (q : ℂ) : AngularProfilePair) = _
    rw [weightedBetaGraphConstant_coe]
    congr 1
    ext x
    simp
  have hFactor : weightedBetaGraphUpsilon hr₁ U z Ω = L R := by
    rw [hΩ]
    exact weightedBetaGraphUpsilon_smooth_factor hβ hβ₁ hr hr₁ hq hU hz
      continuous_const continuous_const (fun x => hasDerivAt_const x _) (fun _ _ => by simp)
  have hLZ : L Z = Ω := by
    change c • B Z = Ω
    rw [weightedBetaGraphOperator_constant hβ hβ₁ hr hr₁]
    apply Subtype.ext
    change c • (Z : AngularProfilePair) = (weightedBetaGraphConstant hr hr₁ (q : ℂ) : AngularProfilePair)
    rw [show Z = weightedBetaGraphConstant hr hr₁ (q : ℂ)⁻¹ from rfl, weightedBetaGraphConstant_coe,
      weightedBetaGraphConstant_coe]
    apply Prod.ext
    · ext x
      exact hCq
    · apply ContinuousMap.ext
      intro x
      change c * (0 : ℂ) = 0
      exact mul_zero c
  have hRZ : ‖R - Z‖ ≤ C * ‖z‖ := by
    change ‖R.val - Z.val‖ ≤ C * ‖z‖
    rw [show Z = weightedBetaGraphConstant hr hr₁ (q : ℂ)⁻¹ from rfl, weightedBetaGraphConstant_coe]
    simpa only [h, norm_negI_mul_weightedBeta] using hBound hh
  rw [hFactor, ← hLZ, ← map_sub]
  exact (L.le_opNorm _).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hRZ (norm_nonneg _))

end LevyProbe
