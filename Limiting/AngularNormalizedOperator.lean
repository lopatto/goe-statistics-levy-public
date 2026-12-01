module

public import Limiting.AngularAngleCoordinates
public import Limiting.AngularBetaOperator
public import Limiting.AngularProfileExtension
public import Limiting.AngularRadialScaling
public import Limiting.AngularStablePolar

/-! Radial and beta-coordinate factorization of the actual angular fixed-point operator. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- The common radial transform evaluated in the normalized angular coordinate. -/
def angularNormalizedRadial (β : ℝ) (h : ℂ) (F : AngularProfilePair) (x : ℝ) : ℂ :=
  angularRadialLayer β (F.1 (clampAngularSegment x)) (angularPairing h (normalizedAngularDirection x))

theorem angularProfileHomogeneousExtension_scaledSegment (β : ℝ) (F : AngularProfilePair)
    {x c : ℝ} (hx : x ∈ Icc 0 1) (hc : 0 < c) :
    angularProfileHomogeneousExtension β F ((c : ℂ) * normalizedAngularDirection x) =
      ((c ^ β : ℝ) : ℂ) * F.1 (clampAngularSegment x) := by
  let u := (c : ℂ) * normalizedAngularDirection x
  have hRe : u.re = c * x := by rw [Complex.re_ofReal_mul]; rfl
  have hIm : u.im = c * (1 - x) := by rw [Complex.im_ofReal_mul]; rfl
  have hS : u.re + u.im = c := by rw [hRe, hIm]; ring
  have hu : 0 ≤ u.re ∧ 0 ≤ u.im ∧ 0 < u.re + u.im := by
    rw [hRe, hIm, ← mul_add, show x + (1 - x) = 1 by ring, mul_one]
    exact ⟨mul_nonneg hc.le hx.1, mul_nonneg hc.le (sub_nonneg.mpr hx.2), hc⟩
  change angularProfileHomogeneousExtension β F u = _
  rw [angularProfileHomogeneousExtension, ite_eq_left hu, normalizeAngularProfileDirection, hS, hRe,
    mul_div_cancel_left₀ _ hc.ne']

private theorem angularRay_eq_scaledSegment {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    angularRay θ = (angularAngleScale θ : ℂ) * normalizedAngularDirection (angularAngleFraction θ) := by
  have hS := (zero_lt_one.trans_le (one_le_angularAngleScale (Ioo_subset_Icc_self hθ))).ne'
  apply Complex.ext
  · rw [angularRay_re, Complex.re_ofReal_mul]
    change Real.cos θ = angularAngleScale θ * (Real.cos θ / angularAngleScale θ)
    field_simp [hS]
  · rw [angularRay_im, Complex.im_ofReal_mul]
    change Real.sin θ = angularAngleScale θ * (1 - angularAngleFraction θ)
    rw [sub_angularAngleFraction (Ioo_subset_Icc_self hθ)]
    field_simp [hS]

private theorem add_reflected_normalizedAngularDirection {S t v x : ℝ} (hSt : 0 < S + t) :
    (S : ℂ) * normalizedAngularDirection v + (t : ℂ) * reflectAngle (normalizedAngularDirection x) =
      ((S + t : ℝ) : ℂ) * normalizedAngularDirection ((S * v + t * (1 - x)) / (S + t)) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.re_ofReal_mul, reflectAngle_re, normalizedAngularDirection]
    field_simp [hSt.ne']
  · simp only [Complex.add_im, Complex.im_ofReal_mul, reflectAngle_im, normalizedAngularDirection]
    field_simp [hSt.ne']
    ring

private theorem mem_Icc_weightedAngularDirection {S t v x : ℝ} (hS : 0 < S) (ht : 0 < t)
    (hv : v ∈ Icc 0 1) (hx : x ∈ Icc 0 1) :
    (S * v + t * (1 - x)) / (S + t) ∈ Icc 0 1 := by
  refine ⟨div_nonneg (add_nonneg (mul_nonneg hS.le hv.1) (mul_nonneg ht.le (sub_nonneg.mpr hx.2)))
    (add_nonneg hS.le ht.le), (div_le_one (add_pos hS ht)).2 ?_⟩
  exact add_le_add (mul_le_of_le_one_right hS.le hv.2) (mul_le_of_le_one_right ht.le (by linarith [hx.1]))

private theorem normArg_factors {S t v x : ℝ} (hS : 0 < S) (ht : 0 < t) :
    S + S * t = S * (1 + t) ∧
    (S * v + (S * t) * (1 - x)) / (S + S * t) = (v + t * (1 - x)) / (1 + t) := by
  have hT : 0 < 1 + t := by linarith
  refine ⟨by ring, ?_⟩
  field_simp [hS.ne', hT.ne']

private theorem angularUpsilon_radial_integral {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (hz : 0 ≤ z.im) (F : AngularProfilePair) (hF : ∀ x : AngularSegment, 0 < (F.1 x).re)
    {x θ t : ℝ} (hx : x ∈ Icc 0 1) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (ht : 0 < t) :
    let S := angularAngleScale θ
    let v := angularAngleFraction θ
    let u := (S * v + t * (1 - x)) / (S + t)
    let K := angularNormalizedRadial β (-Complex.I * z) F
    (∫ r, angularUpsilonIntegrand β z (angularProfileHomogeneousExtension β F)
      (normalizedAngularDirection x) r θ t ∂positiveRadialMeasure) =
      (((Real.sin (2 * θ) ^ (β - 1) * t ^ (-1 - β) / β : ℝ) : ℂ)) *
      (((S ^ (-β) : ℝ) : ℂ) * K v - (((S + t) ^ (-β) : ℝ) : ℂ) * K u) := by
  dsimp only
  let S := angularAngleScale θ
  let v := angularAngleFraction θ
  let u := (S * v + t * (1 - x)) / (S + t)
  let a := angularRay θ
  let b := a + (t : ℂ) * reflectAngle (normalizedAngularDirection x)
  let h := -Complex.I * z
  let g := angularProfileHomogeneousExtension β F
  let K := angularNormalizedRadial β h F
  let W : ℂ := (Real.sin (2 * θ) ^ (β - 1) * t ^ (-1 - β) : ℝ)
  have hS : 0 < S := zero_lt_one.trans_le (one_le_angularAngleScale (Ioo_subset_Icc_self hθ))
  have hSt : 0 < S + t := add_pos hS ht
  have hv : v ∈ Icc 0 1 := Ioo_subset_Icc_self (mem_Ioo_angularAngleFraction hθ)
  have hu : u ∈ Icc 0 1 := mem_Icc_weightedAngularDirection hS ht hv hx
  have ha : a = (S : ℂ) * normalizedAngularDirection v := angularRay_eq_scaledSegment hθ
  have hb : b = ((S + t : ℝ) : ℂ) * normalizedAngularDirection u := by
    unfold b
    rw [ha]
    exact add_reflected_normalizedAngularDirection hSt
  have hRe : 0 ≤ h.re := by simpa [h, neg_mul, Complex.I_mul_re] using hz
  have hI (a₀ : ℂ) {c y : ℝ} (hc : 0 < c) (hy : y ∈ Icc 0 1)
      (ha₀ : a₀ = (c : ℂ) * normalizedAngularDirection y) :
      IntegrableOn (dampedMomentKernel β β (angularPairing h a₀) (g a₀)) (Ioi 0) := by
    subst a₀
    rw [show g ((c : ℂ) * normalizedAngularDirection y) = _ from
      angularProfileHomogeneousExtension_scaledSegment β F hy hc,
      angularPairing_real_mul_right]
    have hA : 0 < ((((c ^ β : ℝ) : ℂ)) * F.1 (clampAngularSegment y)).re := by
      rw [Complex.re_ofReal_mul]
      exact mul_pos (Real.rpow_pos_of_pos hc _) (hF _)
    have hB : 0 ≤ ((c : ℂ) * angularPairing h (normalizedAngularDirection y)).re := by
      rw [Complex.re_ofReal_mul, re_angularPairing_normalizedAngularDirection]
      exact mul_nonneg hc.le hRe
    exact integrableOn_dampedMomentKernel hβ hβ hB hA.le (Or.inr hA)
  have hEq (a₀ : ℂ) {c y : ℝ} (hc : 0 < c) (hy : y ∈ Icc 0 1)
      (ha₀ : a₀ = (c : ℂ) * normalizedAngularDirection y) :
      dampedMomentIntegral β β (angularPairing h a₀) (g a₀) =
        (β : ℂ)⁻¹ * (((c ^ (-β) : ℝ) : ℂ) * K y) := by
    have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    subst a₀
    rw [show g ((c : ℂ) * normalizedAngularDirection y) = _ from
      angularProfileHomogeneousExtension_scaledSegment β F hy hc,
      angularPairing_real_mul_right, dampedMomentIntegral_scale hc]
    unfold K angularNormalizedRadial angularRadialLayer
    field_simp [hβC]
  rw [Complex.ofReal_div]
  change (∫ r in Ioi (0 : ℝ), angularUpsilonIntegrand β z g (normalizedAngularDirection x) r θ t) =
    (W / (β : ℂ)) * ((((S ^ (-β) : ℝ) : ℂ)) * K v - ((((S + t) ^ (-β) : ℝ) : ℂ)) * K u)
  calc
    _ = ∫ r in Ioi (0 : ℝ), W * (dampedMomentKernel β β (angularPairing h a) (g a) r -
        dampedMomentKernel β β (angularPairing h b) (g b) r) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      change angularUpsilonIntegrand β z g (normalizedAngularDirection x) r θ t = _
      unfold angularUpsilonIntegrand dampedMomentKernel W a b h
      push_cast
      ring
    _ = _ := by
      rw [integral_const_mul, integral_sub (hI a hS hv ha) (hI b hSt hu hb)]
      change W * (dampedMomentIntegral β β (angularPairing h a) (g a) -
        dampedMomentIntegral β β (angularPairing h b) (g b)) = _
      rw [hEq a hS hv ha, hEq b hSt hu hb]
      ring

private theorem angularUpsilon_increment_integral {β S : ℝ} (hS : 0 < S)
    (K : ℝ → ℂ) (x v : ℝ) :
    (∫ t in Ioi (0 : ℝ), ((t ^ (-1 - β) / β : ℝ) : ℂ) *
      (((S ^ (-β) : ℝ) : ℂ) * K v - (((S + t) ^ (-β) : ℝ) : ℂ) *
        K ((S * v + t * (1 - x)) / (S + t)))) =
      ((S ^ (-2 * β) / β : ℝ) : ℂ) * angularBetaIncrement β K x v := by
  let W (t : ℝ) := ((t ^ (-1 - β) / β : ℝ) : ℂ) *
    (((S ^ (-β) : ℝ) : ℂ) * K v - (((S + t) ^ (-β) : ℝ) : ℂ) *
      K ((S * v + t * (1 - x)) / (S + t)))
  let J (y : ℝ) := (y ^ (-1 - β) : ℝ) •
    (K v - ((1 + y) ^ (-β) : ℝ) • K ((v + y * (1 - x)) / (1 + y)))
  have hScale : (∫ t in Ioi (0 : ℝ), W t) = ∫ y in Ioi (0 : ℝ), (S : ℂ) * W (S * y) := by
    rw [integral_const_mul, ← Complex.real_smul]
    simpa only [mul_zero] using (integral_comp_mul_left_Ioi' W 0 hS).symm
  have hAt (y : ℝ) (hy : 0 < y) :
      (S : ℂ) * W (S * y) = ((S ^ (-2 * β) / β : ℝ) : ℂ) * J y := by
    have hyOne : 0 < 1 + y := by linarith
    have hG := normArg_factors (v := v) (x := x) hS hy
    have hP : S * S ^ (-1 - β) * S ^ (-β) = S ^ (-2 * β) := by
      calc
        _ = S ^ (1 : ℝ) * S ^ (-1 - β) * S ^ (-β) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hS, ← Real.rpow_add hS]; congr 1; ring
    unfold W J
    rw [hG.2, hG.1, Real.mul_rpow hS.le hy.le, Real.mul_rpow hS.le hyOne.le, Complex.real_smul,
      Complex.real_smul]
    rw [← hP]
    push_cast
    ring
  change (∫ t in Ioi (0 : ℝ), W t) = _
  rw [hScale, setIntegral_congr_fun measurableSet_Ioi (fun y hy => hAt y hy), integral_const_mul]
  unfold angularBetaIncrement angularBetaArgument
  rw [← integral_angularIncrement_to_beta K x v]

/-- The actual polar operator factors through one radial layer and a normalized beta kernel. -/
theorem angularUpsilonTransform_eq_angularBetaOperator {β : ℝ} (hβ : 0 < β) {z : ℂ} (hz : 0 ≤ z.im)
    (F : AngularProfilePair) (hF : ∀ x : AngularSegment, 0 < (F.1 x).re) {x : ℝ} (hx : x ∈ Icc 0 1) :
    angularUpsilonTransform β z (angularProfileHomogeneousExtension β F) (normalizedAngularDirection x) =
      angularBetaOperator β (angularNormalizedRadial β (-Complex.I * z) F) x := by
  let g := angularProfileHomogeneousExtension β F
  let K := angularNormalizedRadial β (-Complex.I * z) F
  let W (θ : ℝ) := Real.sin (2 * θ) ^ (β - 1) * angularAngleScale θ ^ (-2 * β)
  let M := angularBetaIncrement β K x
  let c : ℂ := ((2 : ℝ) ^ (1 - β) * β / Real.Gamma β ^ 2 : ℝ)
  have hAt (θ : ℝ) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
      (∫ t, ∫ r, angularUpsilonIntegrand β z g (normalizedAngularDirection x) r θ t
        ∂positiveRadialMeasure ∂positiveRadialMeasure) =
      (β : ℂ)⁻¹ * (W θ • M (angularAngleFraction θ)) := by
    let S := angularAngleScale θ
    let v := angularAngleFraction θ
    let W₀ : ℂ := (Real.sin (2 * θ) ^ (β - 1) : ℝ)
    have hS : 0 < S := zero_lt_one.trans_le (one_le_angularAngleScale (Ioo_subset_Icc_self hθ))
    have h := angularUpsilon_increment_integral (β := β) hS K x v
    change (∫ t in Ioi (0 : ℝ), ∫ r, angularUpsilonIntegrand β z g (normalizedAngularDirection x) r θ t
      ∂positiveRadialMeasure) = _
    calc
      _ = ∫ t in Ioi (0 : ℝ), W₀ * (((t ^ (-1 - β) / β : ℝ) : ℂ) *
          (((S ^ (-β) : ℝ) : ℂ) * K v - (((S + t) ^ (-β) : ℝ) : ℂ) *
            K ((S * v + t * (1 - x)) / (S + t)))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        rw [angularUpsilon_radial_integral hβ hz F hF hx hθ ht]
        unfold W₀ K S v
        push_cast
        ring
      _ = _ := by
        rw [integral_const_mul, h]
        unfold W W₀ M S v
        rw [Complex.real_smul]
        push_cast
        ring
  change c * (∫ θ in Ioo 0 (Real.pi / 2), ∫ t, ∫ r,
    angularUpsilonIntegrand β z g (normalizedAngularDirection x) r θ t
      ∂positiveRadialMeasure ∂positiveRadialMeasure) = _
  rw [setIntegral_congr_fun measurableSet_Ioo hAt, integral_const_mul, ← mul_assoc]
  unfold W
  rw [integral_angularAngle_to_beta M]
  unfold angularBetaOperator
  change (c * (β : ℂ)⁻¹) * (((2 : ℝ) ^ (β - 1)) •
      ∫ v in Ioo (0 : ℝ) 1, (v ^ (β - 1) * (1 - v) ^ (β - 1) : ℝ) • M v) = _
  rw [Complex.real_smul, ← mul_assoc]
  congr 1
  have hPow : (2 : ℝ) ^ (1 - β) * 2 ^ (β - 1) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 1 - β + (β - 1) = 0 by ring, Real.rpow_zero]
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  unfold c
  push_cast
  have hP : ((↑((2 : ℝ) ^ (1 - β)) : ℂ)) * (↑((2 : ℝ) ^ (β - 1)) : ℂ) = 1 := by exact_mod_cast hPow
  calc
    _ = ((↑((2 : ℝ) ^ (1 - β)) : ℂ) * (↑((2 : ℝ) ^ (β - 1)) : ℂ)) *
        ((β : ℂ) * (β : ℂ)⁻¹) * ((Real.Gamma β : ℂ) ^ 2)⁻¹ := by ring
    _ = _ := by rw [hP, mul_inv_cancel₀ hβC, one_mul, one_mul]

end LevyProbe
