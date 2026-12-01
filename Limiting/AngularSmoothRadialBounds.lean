module

public import Limiting.AngularSmoothRadial

/-! The radial layer is Lipschitz in both components of the weighted graph. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate Real

namespace LevyProbe

def radialMomentBound (β a q : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-(a * t ^ β))

theorem radialMomentBound_nonneg (β a q : ℝ) : 0 ≤ radialMomentBound β a q :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le

private theorem norm_angularLinearRate_deriv_le {H : ℝ} {h : ℂ} (hh : ‖h‖ ≤ H) : ‖h - conj h‖ ≤ 2 * H := by
  calc
    _ ≤ ‖h‖ + ‖conj h‖ := norm_sub_le _ _
    _ ≤ _ := by rw [Complex.norm_conj]; linarith

/-- On the positive part of the segment the artificial extension is inactive. -/
theorem angularSmoothRadial_eq_of_re_ge {β a x : ℝ} (h : ℂ) (F : AngularProfilePair)
    {H : ℝ → ℂ} (hx : x ∈ Icc 0 1) (hVal : H x = F.1 ⟨x, hx⟩) (hA : a ≤ (H x).re) :
    angularSmoothRadial β a h H x = angularNormalizedRadial β h F x := by
  unfold angularSmoothRadial angularNormalizedRadial angularLinearRate
  rw [angularPositiveRate_eq hA, hVal, ← clampAngularSegment_coe ⟨x, hx⟩]

theorem exists_norm_angularSmoothRadial_sub_le {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℂ}, 0 ≤ h.re → ∀ {H G : ℝ → ℂ} {x : ℝ},
      a ≤ (H x).re → a ≤ (G x).re →
      ‖angularSmoothRadial β a h H x - angularSmoothRadial β a h G x‖ ≤ C * ‖H x - G x‖ := by
  let C := β * radialMomentBound β a (β + β)
  refine ⟨C, mul_nonneg hβ.le (radialMomentBound_nonneg _ _ _), ?_⟩
  intro h hh H G x hH hG
  let B := angularLinearRate h x
  have hB : 0 ≤ B.re := by unfold B angularLinearRate; rwa [re_angularPairing_normalizedAngularDirection]
  unfold angularSmoothRadial angularRadialLayer
  rw [angularPositiveRate_eq hH, angularPositiveRate_eq hG, ← mul_sub, norm_mul, Complex.norm_of_nonneg hβ.le,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_dampedMomentIntegral_sub_le hβ hβ ha hB hH hG) hβ.le

/-- The value and derivative differences enter the weighted radial estimate
separately. Bounded spectral parameters control the differentiated phase. -/
theorem norm_weightedAngularSmoothRadialDerivative_sub_le_mixed {β r a K : ℝ}
    (hβ : 0 < β) (hr : 0 ≤ r) (ha : 0 < a) (hK : 0 ≤ K)
    {h : ℂ} (hh : 0 ≤ h.re) (hNorm : ‖h‖ ≤ K)
    {H dH G dG : ℝ → ℂ} {x : ℝ} (hx : x ∈ Icc 0 1)
    (hH : a ≤ (H x).re) (hG : a ≤ (G x).re) :
    let R := radialMomentBound β a (β + β)
    let L := radialMomentBound β a (β + 1 + β)
    let L' := radialMomentBound β a (β + β + β)
    let W := angularCenterWeight x ^ r
    ‖(W : ℝ) • (angularSmoothRadialDerivative β a h H dH x -
      angularSmoothRadialDerivative β a h G dG x)‖ ≤
      β * ((2 * K * L * ‖H x - G x‖ +
        R * ‖(W : ℝ) • (dH x - dG x)‖) + ‖(W : ℝ) • dG x‖ * L' * ‖H x - G x‖) := by
  intro R L L' W₀
  let D := ‖H x - G x‖
  let D' := ‖(angularCenterWeight x ^ r : ℝ) • (dH x - dG x)‖
  let M := ‖(angularCenterWeight x ^ r : ℝ) • dG x‖
  let hM : 0 ≤ M := norm_nonneg _
  let B := angularLinearRate h x
  let W := angularCenterWeight x ^ r
  let Q (q : ℝ) (s : ℂ) := dampedMomentIntegral β q B s
  have hB : 0 ≤ B.re := by unfold B angularLinearRate; rwa [re_angularPairing_normalizedAngularDirection]
  have hW₀ : 0 ≤ W := Real.rpow_nonneg (abs_nonneg _) _
  have hW₁ : W ≤ 1 := Real.rpow_le_one (abs_nonneg _) (angularCenterWeight_le_one hx) hr
  have hQL (q : ℝ) (hq : 0 < q) : ‖Q q (H x) - Q q (G x)‖ ≤ radialMomentBound β a (q + β) * D :=
    norm_dampedMomentIntegral_sub_le hβ hq ha hB hH hG
  have hQ : ‖Q (β + β) (H x)‖ ≤ R := norm_dampedMomentIntegral_le_fractional hβ (by positivity) ha hB hH
  let d := h - conj h
  let U := (W : ℂ) * ((-d) * (Q (β + 1) (H x) - Q (β + 1) (G x)))
  let V := ((W : ℂ) * (dH x - dG x)) * Q (β + β) (H x)
  let Z := ((W : ℂ) * dG x) * (Q (β + β) (H x) - Q (β + β) (G x))
  have hU : ‖U‖ ≤ 2 * K * L * D := by
    unfold U
    rw [norm_mul, Complex.norm_of_nonneg hW₀, norm_mul, norm_neg]
    have hU₀ := mul_le_mul (norm_angularLinearRate_deriv_le hNorm) (hQL (β + 1) (by positivity))
      (norm_nonneg _) (by positivity : 0 ≤ 2 * K)
    have hProd : 0 ≤ ‖d‖ * ‖Q (β + 1) (H x) - Q (β + 1) (G x)‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    exact ((mul_le_of_le_one_left hProd hW₁).trans hU₀).trans_eq (by unfold L; ring)
  have hV' : ‖V‖ ≤ R * D' := by
    unfold V
    rw [norm_mul, ← Complex.real_smul]
    exact (mul_le_mul le_rfl hQ (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hZ : ‖Z‖ ≤ M * L' * D := by
    unfold Z
    rw [norm_mul, ← Complex.real_smul]
    exact (mul_le_mul le_rfl (hQL (β + β) (by positivity)) (norm_nonneg _) hM).trans_eq (by unfold L'; ring)
  have hEq : (W : ℝ) •
      (angularSmoothRadialDerivative β a h H dH x - angularSmoothRadialDerivative β a h G dG x) =
      (β : ℂ) * (U - V - Z) := by
    unfold angularSmoothRadialDerivative
    rw [angularPositiveRate_eq hH, angularPositiveRate_eq hG,
      angularPositiveRateDerivative_eq hH, angularPositiveRateDerivative_eq hG, Complex.real_smul]
    unfold U V Z d Q B
    ring
  rw [hEq, norm_mul, Complex.norm_of_nonneg hβ.le]
  calc
    _ ≤ β * ((‖U‖ + ‖V‖) + ‖Z‖) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) hβ.le
    _ ≤ β * ((2 * K * L * D + R * D') + M * L' * D) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hU hV') hZ) hβ.le
    _ = _ := rfl

/-- The weighted radial derivative difference is controlled by the value and weighted
tangential derivative differences, uniformly at a positive floor. -/
theorem exists_norm_weightedAngularSmoothRadialDerivative_sub_le {β r a K M : ℝ}
    (hβ : 0 < β) (hr : 0 ≤ r) (ha : 0 < a) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℂ}, 0 ≤ h.re → ‖h‖ ≤ K →
      ∀ {H dH G dG : ℝ → ℂ} {x : ℝ}, x ∈ Icc 0 1 → a ≤ (H x).re → a ≤ (G x).re →
      ‖(angularCenterWeight x ^ r : ℝ) • dG x‖ ≤ M → ∀ {D : ℝ}, 0 ≤ D →
      ‖H x - G x‖ ≤ D → ‖(angularCenterWeight x ^ r : ℝ) • (dH x - dG x)‖ ≤ D →
      ‖(angularCenterWeight x ^ r : ℝ) •
        (angularSmoothRadialDerivative β a h H dH x - angularSmoothRadialDerivative β a h G dG x)‖ ≤ C * D := by
  let R := radialMomentBound β a (β + β)
  let L := radialMomentBound β a (β + 1 + β)
  let L' := radialMomentBound β a (β + β + β)
  let C := β * (2 * K * L + R + M * L')
  have hR : 0 ≤ R := radialMomentBound_nonneg _ _ _
  have hL : 0 ≤ L := radialMomentBound_nonneg _ _ _
  have hL' : 0 ≤ L' := radialMomentBound_nonneg _ _ _
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro h hh hNorm H dH G dG x hx hH hG hDG D hD hV hW
  refine (norm_weightedAngularSmoothRadialDerivative_sub_le_mixed hβ hr ha hK hh hNorm
    (dH := dH) (dG := dG) hx hH hG).trans ?_
  change β * ((2 * K * L * ‖H x - G x‖ +
    R * ‖(angularCenterWeight x ^ r : ℝ) • (dH x - dG x)‖) +
    ‖(angularCenterWeight x ^ r : ℝ) • dG x‖ * L' * ‖H x - G x‖) ≤ C * D
  calc
    _ ≤ β * ((2 * K * L * D + R * D) + M * L' * D) := by gcongr
    _ = _ := by unfold C; ring

end LevyProbe
