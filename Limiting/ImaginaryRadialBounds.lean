module

public import Limiting.AngularSmoothRadial

/-! Linear spectral damping makes the radial map small at large imaginary height. -/

@[expose] public section

open MeasureTheory Set
open scoped ComplexConjugate Real

namespace LevyProbe

/-- The radial difference retains the inverse-height factor from linear damping. -/
theorem norm_dampedMomentIntegral_sub_le_linear {β q b : ℝ}
    (hβ : 0 < β) (hq : 0 < q) (hb : 0 < b)
    {h x y : ℂ} (hh : b ≤ h.re) (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) :
    ‖dampedMomentIntegral β q h x - dampedMomentIntegral β q h y‖ ≤
      b^(-(q+β)) * Real.Gamma (q+β) * ‖x-y‖ := by
  have hh' := hb.trans_le hh
  have hX := integrableOn_dampedMomentKernel hβ hq hh'.le hx (Or.inl hh')
  have hY := integrableOn_dampedMomentKernel hβ hq hh'.le hy (Or.inl hh')
  have hB : IntegrableOn (fun t : ℝ => t^(q+β-1)*Real.exp (-(b*t))) (Ioi 0) := by
    simpa only [Real.rpow_one,neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := q+β-1)
        (by linarith) zero_lt_one hb)
  have hE : ‖dampedMomentIntegral β q h x - dampedMomentIntegral β q h y‖ ≤
      (∫ t in Ioi (0:ℝ), t^(q+β-1)*Real.exp (-(b*t))) * ‖x-y‖ := by
    unfold dampedMomentIntegral
    rw [← integral_sub hX hY,← integral_mul_const]
    apply (norm_integral_le_integral_norm _).trans
    refine integral_mono_ae (hX.sub hY).norm (hB.mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htPos : 0 < t := ht
    let u := -(t:ℂ)*h - ((t^β:ℝ):ℂ)*x
    let v := -(t:ℂ)*h - ((t^β:ℝ):ℂ)*y
    have hRe (w : ℂ) (hw : 0 ≤ w.re) :
        (-(t:ℂ)*h - ((t^β:ℝ):ℂ)*w).re ≤ -(b*t) := by
      rw [Complex.sub_re,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
      nlinarith [mul_le_mul_of_nonneg_left hh htPos.le, mul_nonneg (Real.rpow_nonneg htPos.le β) hw]
    have hExp := norm_cexp_sub_le_of_re_le (hRe x hx) (hRe y hy)
    change ‖Complex.exp u-Complex.exp v‖ ≤ Real.exp (-(b*t))*‖u-v‖ at hExp
    have hDiff : u-v = -((t^β:ℝ):ℂ)*(x-y) := by dsimp [u,v]; ring
    rw [hDiff,norm_mul,norm_neg,Complex.norm_of_nonneg (Real.rpow_nonneg htPos.le β)] at hExp
    unfold dampedMomentKernel
    rw [← mul_sub,norm_mul,Complex.norm_of_nonneg (Real.rpow_nonneg htPos.le _)]
    calc
      _ ≤ t^(q-1)*(Real.exp (-(b*t))*(t^β*‖x-y‖)) :=
        mul_le_mul_of_nonneg_left hExp (Real.rpow_nonneg htPos.le _)
      _ = _ := by
        rw [show q+β-1 = (q-1)+β by ring, Real.rpow_add htPos]
        ring
  refine hE.trans_eq ?_
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < q+β) hb,
    one_div,Real.inv_rpow hb.le,Real.rpow_neg hb.le]

private theorem angularLinearRate_ofReal (η x : ℝ) :
    angularLinearRate (η:ℂ) x = (η:ℂ) := by
  simp [angularLinearRate,angularPairing,normalizedAngularDirection]
  ring

/-- At imaginary height the radial value difference has a decaying Lipschitz constant. -/
theorem norm_angularSmoothRadial_ofReal_sub_le {β a η : ℝ}
    (hβ : 0 < β) (ha : 0 ≤ a) (hη : 0 < η)
    {H G : ℝ → ℂ} {x : ℝ} (hH : a ≤ (H x).re) (hG : a ≤ (G x).re) :
    ‖angularSmoothRadial β a (η:ℂ) H x - angularSmoothRadial β a (η:ℂ) G x‖ ≤
      (β * η^(-(β+β)) * Real.Gamma (β+β)) * ‖H x-G x‖ := by
  unfold angularSmoothRadial angularRadialLayer
  rw [angularPositiveRate_eq hH,angularPositiveRate_eq hG,angularLinearRate_ofReal,
    ← mul_sub,norm_mul,Complex.norm_of_nonneg hβ.le]
  have h := norm_dampedMomentIntegral_sub_le_linear (β := β) hβ hβ hη
    (h := (η:ℂ)) (by simp) (ha.trans hH) (ha.trans hG)
  exact (mul_le_mul_of_nonneg_left h hβ.le).trans_eq (by ring)

/-- The tangential derivative against a constant profile has the same decaying
factor, since the linear damping has no tangential derivative. -/
theorem norm_weightedAngularSmoothRadialDerivative_ofReal_le {β a η r : ℝ}
    (hβ : 0 < β) (ha : 0 ≤ a) (hη : 0 < η) {H d : ℝ → ℂ} {x : ℝ}
    (hH : a ≤ (H x).re) :
    ‖(angularCenterWeight x^r : ℝ) • angularSmoothRadialDerivative β a (η:ℂ) H d x‖ ≤
      (β * η^(-(β+β)) * Real.Gamma (β+β)) * ‖(angularCenterWeight x^r : ℝ) • d x‖ := by
  unfold angularSmoothRadialDerivative
  rw [angularPositiveRate_eq hH,angularPositiveRateDerivative_eq hH,angularLinearRate_ofReal]
  simp only [Complex.conj_ofReal,sub_self,neg_zero,zero_mul,zero_sub,norm_smul,
    norm_mul,norm_neg,Complex.norm_of_nonneg hβ.le]
  have hQ := norm_dampedMomentIntegral_le_linear (β := β) (q := β+β)
    (by positivity) hη (h := (η:ℂ)) (by simp) (ha.trans hH)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hQ (norm_nonneg (d x))) hβ.le) (norm_nonneg _)).trans_eq ?_
  ring

end LevyProbe
