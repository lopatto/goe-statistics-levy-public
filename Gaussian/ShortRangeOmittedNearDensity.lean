module

public import Gaussian.ShortRangeOmittedResolventMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The near-window principal-value estimate in LSY (3.59)–(3.60). -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

theorem shortRangeRealResolvent_neg (η d : ℝ) :
    shortRangeRealResolvent η (-d) = -shortRangeRealResolvent η d := by
  rw [shortRangeRealResolvent,neg_sq,neg_div]
  rfl

theorem abs_shortRangeRealResolvent_le_inv_abs {η d : ℝ} (hη : 0 < η) (hd : d ≠ 0) :
    |shortRangeRealResolvent η d| ≤ |d|⁻¹ := by
  have hDen : 0 < d^2+η^2 := shortRangeResolvent_denom_pos hη
  rw [shortRangeRealResolvent,abs_div,abs_of_pos hDen]
  apply (div_le_iff₀ hDen).2
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ (abs_pos.2 hd)).2
  nlinarith only [sq_abs d,sq_nonneg η]

private theorem intervalIntegral_shortRangeRealResolvent_symmetric (η r : ℝ) :
    (∫ x in -r..r, shortRangeRealResolvent η x) = 0 := by
  have h := intervalIntegral.integral_comp_neg (f:=shortRangeRealResolvent η) (a:=-r) (b:=r)
  simp_rw [shortRangeRealResolvent_neg,intervalIntegral.integral_neg,neg_neg] at h
  linarith only [h]

/-- The integral of the odd regularized real kernel on an asymmetric interval is bounded
by the unmatched length divided by the smaller radius, uniformly in the height. -/
theorem abs_intervalIntegral_shortRangeRealResolvent_le_imbalance {η L R : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hR : 0 < R) (E : ℝ) :
    |∫ x in E-L..E+R, shortRangeRealResolvent η (E-x)| ≤ |L-R|/min L R := by
  let f := shortRangeRealResolvent η
  have hc : Continuous f := by
    unfold f shortRangeRealResolvent
    exact continuous_id.div ((continuous_id.pow 2).add continuous_const)
      (fun _ => (shortRangeResolvent_denom_pos hη).ne')
  have hComp : (∫ x in E-L..E+R, f (E-x)) = ∫ u in -R..L, f u := by
    rw [intervalIntegral.integral_comp_sub_left,
      show E-(E+R) = -R by ring,show E-(E-L) = L by ring]
  change |∫ x in E-L..E+R, f (E-x)| ≤ _
  rw [hComp]
  have hBound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      |∫ u in a..b, f u| ≤ (b-a)/a := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=f) (a:=a) (b:=b) (C:=a⁻¹) fun x hx => by
        rw [uIoc_of_le hab] at hx
        have hX : 0 < x := ha.trans hx.1
        have hVal : |f x| ≤ |x|⁻¹ := abs_shortRangeRealResolvent_le_inv_abs hη hX.ne'
        rw [Real.norm_eq_abs]
        exact hVal.trans (inv_anti₀ ha (by rw [abs_of_pos hX]; exact hx.1.le))
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hab),div_eq_mul_inv,mul_comm] using hh
  rcases le_total L R with hLR | hRL
  · have hAdd := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ:=volume) (-R) (-L)) (hc.intervalIntegrable (μ:=volume) (-L) L)
    rw [intervalIntegral_shortRangeRealResolvent_symmetric η L,add_zero] at hAdd
    rw [← hAdd,min_eq_left hLR,abs_of_nonpos (sub_nonpos.2 hLR),neg_sub]
    have hh := intervalIntegral.integral_comp_neg (f:=f) (a:=L) (b:=R)
    simp_rw [show ∀ d, f (-d) = -f d from shortRangeRealResolvent_neg η,
      intervalIntegral.integral_neg] at hh
    rw [← hh,abs_neg]
    exact hBound hL hLR
  · have hAdd := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ:=volume) (-R) R) (hc.intervalIntegrable (μ:=volume) R L)
    rw [intervalIntegral_shortRangeRealResolvent_symmetric η R,zero_add] at hAdd
    rw [← hAdd,min_eq_right hRL,abs_of_nonneg (sub_nonneg.2 hRL)]
    exact hBound hR hRL

/-- The varying density part is bounded by its local modulus times window length.
The constant density part is controlled by the two radii. Both estimates hold
uniformly as the regularization height tends down to zero. -/
theorem abs_intervalIntegral_density_mul_realResolvent_le {η L R K : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hR : 0 < R) (hK : 0 ≤ K)
    (E : ℝ) {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc (E-L) (E+R)))
    (hρE : 0 ≤ ρ E)
    (hMod : ∀ x ∈ Icc (E-L) (E+R), |ρ x-ρ E| ≤ K*|x-E|) :
    |∫ x in E-L..E+R, ρ x*shortRangeRealResolvent η (E-x)| ≤
      K*(L+R)+ρ E*(|L-R|/min L R) := by
  let f (x : ℝ) := shortRangeRealResolvent η (E-x)
  let a := E-L
  let b := E+R
  have hab : a ≤ b := by dsimp [a,b]; linarith only [hL,hR]
  have hf : Continuous f := continuous_shortRangeRealResolvent hη E
  have h1 : IntervalIntegrable (fun x => (ρ x-ρ E)*f x) volume a b :=
    ((hρ.sub continuousOn_const).mul hf.continuousOn).intervalIntegrable_of_Icc hab
  have h2 : IntervalIntegrable (fun x => ρ E*f x) volume a b :=
    (continuous_const.mul hf).intervalIntegrable _ _
  have hSplit : (∫ x in a..b, ρ x*f x) =
      (∫ x in a..b, (ρ x-ρ E)*f x)+ρ E*(∫ x in a..b, f x) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add h1 h2]
    congr 1
    funext x
    ring
  have hPart : |∫ x in a..b, (ρ x-ρ E)*f x| ≤ K*(L+R) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun x => (ρ x-ρ E)*f x) (a:=a) (b:=b) (C:=K) fun x hx => by
        rw [uIoc_of_le hab] at hx
        have hDen : 0 < (E-x)^2+η^2 := shortRangeResolvent_denom_pos hη
        rw [Real.norm_eq_abs,abs_mul]
        calc
          _ ≤ (K*|x-E|)*|f x| := mul_le_mul_of_nonneg_right
            (hMod x (Ioc_subset_Icc_self hx)) (abs_nonneg _)
          _ = K*(((E-x)^2)/((E-x)^2+η^2)) := by
            rw [show f x = (E-x)/((E-x)^2+η^2) from rfl,
              abs_div,abs_of_pos hDen,abs_sub_comm x E]
            calc
              _ = (K*(|E-x| * |E-x|))/((E-x)^2+η^2) := by ring
              _ = _ := by rw [← sq,sq_abs,mul_div_assoc]
          _ ≤ K := by
            have hh : (E-x)^2/((E-x)^2+η^2) ≤ 1 := (div_le_iff₀ hDen).2
              (by rw [one_mul]; exact le_add_of_nonneg_right (sq_nonneg η))
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hK
    have hlen : b-a = L+R := by dsimp [a,b]; ring
    simpa only [Real.norm_eq_abs,hlen,abs_of_nonneg (add_nonneg hL.le hR.le)] using hh
  change |∫ x in a..b, ρ x*f x| ≤ _
  rw [hSplit]
  refine (abs_add_le ..).trans (add_le_add hPart ?_)
  rw [abs_mul,abs_of_nonneg hρE]
  exact mul_le_mul_of_nonneg_left
    (abs_intervalIntegral_shortRangeRealResolvent_le_imbalance hη hL hR E) hρE

end LevyProbe
