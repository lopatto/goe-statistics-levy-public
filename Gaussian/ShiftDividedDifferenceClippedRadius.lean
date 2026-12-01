module

public import Gaussian.ShiftDividedDifferenceLocalError
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! The second-height Cauchy disk can be clipped to stay in an available
local-law corridor. The divided difference retains separate first and
second height losses. -/

@[expose] public section
noncomputable section

open Set

namespace LevyProbe

theorem norm_value_deriv_shiftDividedDifference_le_of_clipped_radius
    {f : ℂ → ℂ} {z w : ℂ} (hz : z.im ≠ 0) (hne : z ≠ w)
    (hf : ∀ v : ℂ, v.im ≠ 0 → DifferentiableAt ℂ f v)
    {R E : ℝ} (hR : 0 < R) (hRb : R ≤ |w.im|/2) (hE : 0 ≤ E)
    (hfz : ‖f z‖ ≤ E/|z.im|)
    (hLoc : ∀ v ∈ Metric.closedBall w R, ‖f v‖ ≤ E/|v.im|) :
    ‖(f z-f w)/(z-w)‖ ≤ 5*E/(|z.im| * R) ∧
      ‖deriv (fun v => (f z-f v)/(z-v)) w‖ ≤ 32*E/(|z.im| * R^2) := by
  let a := |z.im|
  let b := |w.im|
  let d := ‖z-w‖
  let S := Metric.closedBall w R
  have ha : 0 < a := abs_pos.mpr hz
  have hb₂ : 0 < b/2 := hR.trans_le hRb
  have hb : 0 < b := by linarith only [hb₂]
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hw : w.im ≠ 0 := abs_pos.mp hb
  have hAb : a ≤ b+d := by
    have h := (abs_add_le w.im (z.im-w.im)).trans
      (add_le_add le_rfl (show |z.im-w.im| ≤ ‖z-w‖ from Complex.abs_im_le_norm (z-w)))
    rw [show w.im+(z.im-w.im) = z.im by ring] at h
    exact h
  have hHeight (v : ℂ) (hv : v ∈ S) : b/2 ≤ |v.im| :=
    half_abs_im_le_of_mem_closedBall (Metric.closedBall_subset_closedBall hRb hv)
  have hNonreal (v : ℂ) (hv : v ∈ S) : v.im ≠ 0 :=
    abs_pos.mp (hb₂.trans_le (hHeight v hv))
  have hSup (v : ℂ) (hv : v ∈ S) : ‖f v‖ ≤ E/(b/2) :=
    (hLoc v hv).trans (div_le_div_of_nonneg_left hE hb₂ (hHeight v hv))
  have hDisk (v : ℂ) {r : ℝ} (hr : 0 < r) (hSub : Metric.closedBall v r ⊆ S) :
      DiffContOnCl ℂ f (Metric.ball v r) := by
    have hDiff : DifferentiableOn ℂ f (Metric.closedBall v r) := fun q hq =>
      (hf q (hNonreal q (hSub hq))).differentiableWithinAt
    refine ⟨hDiff.mono Metric.ball_subset_closedBall,?_⟩
    rw [closure_ball v hr.ne']
    exact hDiff.continuousOn
  have hScalar (C D X : ℝ) (hD : 0 < D) (hX : 0 < X) (hDX : X ≤ C*D) :
      E/D ≤ C*E/X := by
    apply (div_le_div_iff₀ hD hX).mpr
    calc
      E*X ≤ E*(C*D) := mul_le_mul_of_nonneg_left hDX hE
      _ = C*E*D := by ring
  change ‖(f z-f w)/(z-w)‖ ≤ 5*E/(a*R) ∧
    ‖deriv (fun v => (f z-f v)/(z-v)) w‖ ≤ 32*E/(a*R^2)
  by_cases hClose : d ≤ R/2
  · have hdR : d ≤ R := hClose.trans (by linarith only [hR])
    have hSub : Metric.closedBall w d ⊆ S := Metric.closedBall_subset_closedBall hdR
    have hNear (v : ℂ) (hv : v ∈ Metric.closedBall w d) :
        Metric.closedBall v (R/2) ⊆ S := by
      intro q hq
      apply Metric.mem_closedBall.2
      linarith only [dist_triangle q v w,Metric.mem_closedBall.1 hq,Metric.mem_closedBall.1 hv,hClose]
    have hHalf := half_pos hR
    have hFirst (v : ℂ) (hv : v ∈ Metric.closedBall w d) : ‖fderiv ℂ f v‖ ≤ 4*E/(b*R) := by
      rw [← norm_deriv_eq_norm_fderiv]
      refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hHalf (hDisk v hHalf (hNear v hv))
        (fun q hq => hSup q (hNear v hv (Metric.sphere_subset_closedBall hq)))).trans_eq ?_
      field_simp [hb.ne',hR.ne']
      ring
    have hSecond (v : ℂ) (hv : v ∈ Metric.closedBall w d) :
        ‖deriv (deriv f) v‖ ≤ 16*E/(b*R^2) := by
      have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hHalf
        (hDisk v hHalf (hNear v hv)) (fun q hq => hSup q (hNear v hv (Metric.sphere_subset_closedBall hq)))
      rw [show iteratedDeriv 2 f = deriv (deriv f) by rw [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]] at h
      norm_num at h
      refine h.trans_eq ?_
      field_simp [hb.ne',hR.ne']
      ring
    have hDiff (v : ℂ) (hv : v ∈ Metric.closedBall w d) : DifferentiableAt ℂ f v :=
      hf v (hNonreal v (hSub hv))
    have hDiff' (v : ℂ) (hv : v ∈ Metric.closedBall w d) : DifferentiableAt ℂ (deriv f) v := by
      let U := {q : ℂ | q.im ≠ 0}
      have ho : IsOpen U := Complex.continuous_im.isOpen_preimage _ isClosed_singleton.isOpen_compl
      have hU : DifferentiableOn ℂ f U := fun q hq => (hf q hq).differentiableWithinAt
      exact ((hU.analyticOnNhd ho) v (hNonreal v (hSub hv))).deriv.differentiableAt
    have hzD : z ∈ Metric.closedBall w d := by simp only [Metric.mem_closedBall,dist_eq_norm,d,le_refl]
    have hwD : w ∈ Metric.closedBall w d := Metric.mem_closedBall_self hd.le
    have hDiffValue := Convex.norm_image_sub_le_of_norm_fderiv_le hDiff hFirst (convex_closedBall w d) hwD hzD
    have hHeightClose : a ≤ 5*b/4 := by linarith only [hAb,hClose,hRb]
    constructor
    · rw [norm_div]
      refine ((div_le_iff₀ hd).mpr hDiffValue).trans ?_
      apply (div_le_div_iff₀ (mul_pos hb hR) (mul_pos ha hR)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hHeightClose (show 0 ≤ 4*E*R by positivity)]
    · refine (norm_deriv_dividedDifference_le_of_norm_secondDeriv_le hne hDiff hDiff' hSecond).trans ?_
      apply (div_le_div_iff₀ (by positivity : 0 < b*R^2) (by positivity : 0 < a*R^2)).mpr
      have h := mul_le_mul_of_nonneg_left hHeightClose (show 0 ≤ 16*E*R^2 by positivity)
      have h' : 0 ≤ E*b*R^2 := by positivity
      nlinarith only [h,h']
  · have hRd : R ≤ 2*d := by linarith only [lt_of_not_ge hClose]
    have hRb' : R ≤ b := by linarith only [hRb,hb]
    have hCross : a*R ≤ 3*(b*d) := by
      calc
        _ ≤ (b+d)*R := mul_le_mul_of_nonneg_right hAb hR.le
        _ = b*R+d*R := by ring
        _ ≤ b*(2*d)+d*b :=
          add_le_add (mul_le_mul_of_nonneg_left hRd hb.le) (mul_le_mul_of_nonneg_left hRb' hd.le)
        _ = _ := by ring
    have hfw := hLoc w (Metric.mem_closedBall_self hR.le)
    have hV₁ : (E/a)/d ≤ 2*E/(a*R) := by
      rw [div_div]
      exact hScalar 2 (a*d) (a*R) (mul_pos ha hd) (mul_pos ha hR)
        (by nlinarith only [mul_le_mul_of_nonneg_left hRd ha.le])
    have hV₂ : (E/b)/d ≤ 3*E/(a*R) := by
      rw [div_div]
      exact hScalar 3 (b*d) (a*R) (mul_pos hb hd) (mul_pos ha hR) hCross
    have hf' : ‖deriv f w‖ ≤ 2*E/(b*R) := by
      refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (hDisk w hR Subset.rfl)
        (fun v hv => hSup v (Metric.sphere_subset_closedBall hv))).trans_eq ?_
      field_simp [hb.ne',hR.ne']
    have hD₁ : (E/a)/d^2 ≤ 4*E/(a*R^2) := by
      rw [div_div]
      apply hScalar 4 (a*d^2) (a*R^2) (by positivity) (by positivity)
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRd 2) ha.le
      nlinarith only [h]
    have hD₂ : (E/b)/d^2 ≤ 6*E/(a*R^2) := by
      rw [div_div]
      apply hScalar 6 (b*d^2) (a*R^2) (by positivity) (by positivity)
      calc
        a*R^2 = (a*R)*R := by ring
        _ ≤ (3*(b*d))*R := mul_le_mul_of_nonneg_right hCross hR.le
        _ ≤ (3*(b*d))*(2*d) := mul_le_mul_of_nonneg_left hRd (by positivity)
        _ = _ := by ring
    have hD₃ : (2*E/(b*R))/d ≤ 6*E/(a*R^2) := by
      rw [div_div]
      have hCross' : a*R^2 ≤ 3*(b*R*d) := by
        have h := mul_le_mul_of_nonneg_right hCross hR.le
        nlinarith only [h]
      have h := hScalar 3 (b*R*d) (a*R^2) (by positivity) (by positivity) hCross'
      rw [show 2*E/(b*R*d)=2*(E/(b*R*d)) by ring,
        show 6*E/(a*R^2)=2*(3*E/(a*R^2)) by ring]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    constructor
    · rw [norm_div]
      refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hfz hfw)) hd.le).trans ?_
      rw [add_div]
      exact (add_le_add hV₁ hV₂).trans_eq (by rw [← add_div]; ring)
    · have hN : ‖f z-f w-(z-w)*deriv f w‖ ≤ E/a+E/b+d*(2*E/(b*R)) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hfz hfw)) ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hf' hd.le
      rw [deriv_dividedDifference_eq_taylorRemainder (hf w hw) hne,norm_div,norm_pow]
      refine (div_le_div_of_nonneg_right hN (sq_nonneg d)).trans ?_
      calc
        _ = (E/a)/d^2+(E/b)/d^2+(2*E/(b*R))/d := by field_simp [ha.ne',hb.ne',hd.ne',hR.ne']
        _ ≤ 4*E/(a*R^2)+6*E/(a*R^2)+6*E/(a*R^2) := add_le_add (add_le_add hD₁ hD₂) hD₃
        _ ≤ 32*E/(a*R^2) := by
          rw [← add_div,← add_div]
          exact div_le_div_of_nonneg_right (by linarith only [hE]) (by positivity)

end LevyProbe
