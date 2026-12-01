module

public import Gaussian.DeformedShiftNativeDerivativeBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! The undifferentiated two-height divided difference has the product
inverse-height error, including arbitrarily close distinct parameters. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- One local half-height disk suffices for the value of an analytic
Stieltjes divided difference, with the standard Cauchy scale near the diagonal. -/
theorem norm_shiftDividedDifference_le_of_local_height_bound
    {f : ℂ → ℂ} {z q : ℂ} (hz : z.im ≠ 0) (hq : q.im ≠ 0) (hne : z ≠ q)
    (hf : ∀ v : ℂ, v.im ≠ 0 → DifferentiableAt ℂ f v)
    {E : ℝ} (hE : 0 ≤ E) (hfz : ‖f z‖ ≤ E/|z.im|)
    (hLoc : ∀ v ∈ Metric.closedBall q (|q.im|/2), ‖f v‖ ≤ E/|v.im|) :
    ‖(f z-f q)/(z-q)‖ ≤ 10*E/(|z.im| * |q.im|) := by
  let a := |z.im|
  let b := |q.im|
  let d := ‖z-q‖
  have ha : 0 < a := abs_pos.mpr hz
  have hb : 0 < b := abs_pos.mpr hq
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hb₂ : 0 < b/2 := half_pos hb
  have hAb : a ≤ b+d := by
    have h := (abs_add_le q.im (z.im-q.im)).trans
      (add_le_add le_rfl (show |z.im-q.im| ≤ ‖z-q‖ from Complex.abs_im_le_norm (z-q)))
    rw [show q.im+(z.im-q.im) = z.im by ring] at h
    exact h
  change ‖(f z-f q)/(z-q)‖ ≤ 10*E/(a*b)
  by_cases hClose : d ≤ b/4
  · let S := Metric.closedBall q d
    have hb₄ : 0 < b/4 := by positivity
    have hSmall : Metric.closedBall q d ⊆ Metric.closedBall q (b/2) :=
      Metric.closedBall_subset_closedBall (by linarith only [hClose,hb])
    have hHeight (v : ℂ) (hv : v ∈ Metric.closedBall q (b/2)) : b/2 ≤ |v.im| :=
      half_abs_im_le_of_mem_closedBall hv
    have hV (v : ℂ) (hv : v ∈ Metric.closedBall q (b/2)) : v.im ≠ 0 :=
      abs_pos.mp (hb₂.trans_le (hHeight v hv))
    have hBound (v : ℂ) (hv : v ∈ S) : ‖fderiv ℂ f v‖ ≤ 8*E/b^2 := by
      have hInc : Metric.closedBall v (b/4) ⊆ Metric.closedBall q (b/2) := by
        intro w hw
        apply Metric.mem_closedBall.2
        linarith only [dist_triangle w v q,Metric.mem_closedBall.1 hw,Metric.mem_closedBall.1 hv,hClose]
      have hD : DifferentiableOn ℂ f (Metric.closedBall v (b/4)) := fun w hw =>
        (hf w (hV w (hInc hw))).differentiableWithinAt
      have hC : DiffContOnCl ℂ f (Metric.ball v (b/4)) := by
        refine ⟨hD.mono Metric.ball_subset_closedBall,?_⟩
        rw [closure_ball v hb₄.ne']
        exact hD.continuousOn
      rw [← norm_deriv_eq_norm_fderiv]
      refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := E/(b/2)) hb₄ hC (fun w hw => ?_)).trans_eq ?_
      · have hw' := hInc (Metric.sphere_subset_closedBall hw)
        exact (hLoc w hw').trans (div_le_div_of_nonneg_left hE hb₂ (hHeight w hw'))
      · field_simp [hb.ne']
        ring
    have hzS : z ∈ S := by simp only [S,Metric.mem_closedBall,dist_eq_norm,d,le_refl]
    have hqS : q ∈ S := Metric.mem_closedBall_self hd.le
    have hDif := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun v hv => hf v (hV v (hSmall hv))) hBound (convex_closedBall q d) hqS hzS
    have hVal : ‖(f z-f q)/(z-q)‖ ≤ 8*E/b^2 := by
      rw [norm_div]
      exact (div_le_iff₀ hd).2 hDif
    refine hVal.trans ((div_le_div_iff₀ (sq_pos_of_pos hb) (mul_pos ha hb)).2 ?_)
    have hA : a ≤ 5*b/4 := by linarith only [hAb,hClose]
    nlinarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ 8*E*b by positivity)]
  · have hdB : b/4 ≤ d := le_of_lt (lt_of_not_ge hClose)
    have hdA : a/5 ≤ d := by linarith only [hAb,hdB]
    have hfq := hLoc q (Metric.mem_closedBall_self hb₂.le)
    rw [norm_div]
    refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hfz hfq)) hd.le).trans ?_
    rw [add_div]
    have h₁ : (E/a)/d ≤ 4*E/(a*b) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hdB).trans_eq (by field_simp [ha.ne',hb.ne'])
    have h₂ : (E/b)/d ≤ 5*E/(a*b) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hdA).trans_eq (by field_simp [ha.ne',hb.ne'])
    exact (add_le_add h₁ h₂).trans (by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hE]) (by positivity))

end LevyProbe
