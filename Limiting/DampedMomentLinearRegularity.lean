module

public import Limiting.DampedMomentIntegral

/-! The dependence of the radial kernel on its linear damping coefficient. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

private theorem norm_dampedMomentKernel_sub_linear_le {β q a t : ℝ} (ht : 0 < t)
    {h k x : ℂ} (hh : 0 ≤ h.re) (hk : 0 ≤ k.re) (hx : a ≤ x.re) :
    ‖dampedMomentKernel β q h x t-dampedMomentKernel β q k x t‖ ≤
      (t^q*Real.exp (-(a*t^β)))*‖h-k‖ := by
  let m := t^β
  have hm : 0 ≤ m := Real.rpow_nonneg ht.le _
  have h₁ : (-(t:ℂ)*h).re ≤ 0 := by
    rw [neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
    exact neg_nonpos.mpr (mul_nonneg ht.le hh)
  have h₂ : (-(t:ℂ)*k).re ≤ 0 := by
    rw [neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
    exact neg_nonpos.mpr (mul_nonneg ht.le hk)
  have hE := norm_cexp_sub_le_of_re_le h₁ h₂
  rw [Real.exp_zero,one_mul,← mul_sub,norm_mul,norm_neg,Complex.norm_of_nonneg ht.le] at hE
  have hD : ‖Complex.exp (-(m:ℂ)*x)‖ ≤ Real.exp (-(a*m)) := by
    rw [Complex.norm_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hx hm])
  have hSep (z : ℂ) : Complex.exp (-(t:ℂ)*z-((t^β : ℝ):ℂ)*x) =
      Complex.exp (-(t:ℂ)*z)*Complex.exp (-(m:ℂ)*x) := by
    rw [← Complex.exp_add]
    congr 1
    unfold m
    ring
  unfold dampedMomentKernel
  rw [hSep h,hSep k,← mul_sub,← sub_mul,norm_mul,norm_mul,Complex.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  calc
    _ ≤ t^(q-1)*((t*‖h-k‖)*Real.exp (-(a*m))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hE hD (norm_nonneg _) (by positivity)) (Real.rpow_nonneg ht.le _)
    _ = _ := by
      have hPow : t^(q-1)*t = t^q := by
        calc
          _ = t^(q-1)*t^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add ht]; congr 1; ring
      rw [show t^(q-1)*((t*‖h-k‖)*Real.exp (-(a*m))) =
          (t^(q-1)*t)*(Real.exp (-(a*m))*‖h-k‖) by ring,hPow]
      simp only [m,mul_assoc]

/-- Uniform continuity in the linear coefficient at any positive fractional floor. -/
theorem norm_dampedMomentIntegral_sub_linear_le {β q a : ℝ}
    (hβ : 0 < β) (hq : 0 < q) (ha : 0 < a) {h k x : ℂ}
    (hh : 0 ≤ h.re) (hk : 0 ≤ k.re) (hx : a ≤ x.re) :
    ‖dampedMomentIntegral β q h x-dampedMomentIntegral β q k x‖ ≤
      (∫ t in Ioi (0:ℝ), t^q*Real.exp (-(a*t^β)))*‖h-k‖ := by
  have hF := integrableOn_dampedMomentKernel hβ hq hh (ha.le.trans hx) (Or.inr (ha.trans_le hx))
  have hG := integrableOn_dampedMomentKernel hβ hq hk (ha.le.trans hx) (Or.inr (ha.trans_le hx))
  have hB : IntegrableOn (fun t : ℝ => t^q*Real.exp (-(a*t^β))) (Ioi 0) := by
    simpa only [neg_mul] using (integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := q) (by linarith) hβ ha)
  unfold dampedMomentIntegral
  rw [← integral_sub hF hG,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hF.sub hG).norm (hB.mul_const _) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_dampedMomentKernel_sub_linear_le ht hh hk hx

end LevyProbe
