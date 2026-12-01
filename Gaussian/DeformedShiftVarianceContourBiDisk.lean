module

public import Gaussian.DeformedShiftVarianceContourLogAnalytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The almost-analytic height factors cancel the Cauchy losses on the
two half-height disks. -/

@[expose] public section
noncomputable section

open Set Function

namespace LevyProbe

/-- The kernel left by moving the imaginary derivative part of both
horizontal weights onto their jointly holomorphic kernel. -/
def deformedShiftVarianceContourFilteredKernel (K : ℂ → ℂ → ℂ) (z w : ℂ) : ℂ :=
  K z w-(z.im:ℂ)*Complex.I*deriv (fun v => K v w) z-
    (w.im:ℂ)*Complex.I*deriv (K z) w+
    ((z.im:ℂ)*Complex.I)*((w.im:ℂ)*Complex.I)*
      deriv (fun v => deriv (fun q => K q v) z) w

private theorem varianceContour_cauchy_halfHeight
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {v : ℂ | v.im ≠ 0})
    {z : ℂ} (hz : z.im ≠ 0) {M : ℝ}
    (hLoc : ∀ v ∈ Metric.closedBall z (|z.im|/2), ‖F v‖ ≤ M) :
    ‖deriv F z‖ ≤ M/(|z.im|/2) := by
  let r := |z.im|/2
  have hr : 0 < r := half_pos (abs_pos.mpr hz)
  have hS (v : ℂ) (hv : v ∈ Metric.closedBall z r) : v.im ≠ 0 :=
    abs_pos.mp (hr.trans_le (half_abs_im_le_of_mem_closedBall hv))
  have hD : DifferentiableOn ℂ F (Metric.closedBall z r) := hF.mono hS
  have hC : DiffContOnCl ℂ F (Metric.ball z r) := by
    refine ⟨hD.mono Metric.ball_subset_closedBall,?_⟩
    rw [closure_ball z hr.ne']
    exact hD.continuousOn
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hC
    (fun v hv => hLoc v (Metric.sphere_subset_closedBall hv))

theorem norm_deformedShiftVarianceContourFilteredKernel_le_of_halfHeight_disks
    {K : ℂ → ℂ → ℂ}
    (hK : let S := {v : ℂ | v.im ≠ 0}; AnalyticOnNhd ℂ (uncurry K) (S ×ˢ S))
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) {M : ℝ}
    (hLoc : ∀ v ∈ Metric.closedBall z (|z.im|/2),
      ∀ q ∈ Metric.closedBall w (|w.im|/2), ‖K v q‖ ≤ M) :
    ‖deformedShiftVarianceContourFilteredKernel K z w‖ ≤ 9*M := by
  let S := {v : ℂ | v.im ≠ 0}
  let rz := |z.im|/2
  let rw := |w.im|/2
  have hz₀ := abs_pos.mpr hz
  have hw₀ := abs_pos.mpr hw
  have hrz : 0 < rz := half_pos hz₀
  have hrw : 0 < rw := half_pos hw₀
  have hS : IsOpen S := isOpen_ne_fun Complex.continuous_im continuous_const
  have hZ (v : ℂ) (hv : v ∈ Metric.closedBall z rz) : v ∈ S :=
    abs_pos.mp (hrz.trans_le (half_abs_im_le_of_mem_closedBall hv))
  have hW (v : ℂ) (hv : v ∈ Metric.closedBall w rw) : v ∈ S :=
    abs_pos.mp (hrw.trans_le (half_abs_im_le_of_mem_closedBall hv))
  have hzw : ‖K z w‖ ≤ M :=
    hLoc z (Metric.mem_closedBall_self hrz.le) w (Metric.mem_closedBall_self hrw.le)
  have hK1 (q : ℂ) (hq : q ∈ S) : DifferentiableOn ℂ (fun v => K v q) S :=
    hK.differentiableOn.comp (differentiableOn_id.prodMk (differentiableOn_const (c:=q) (s:=S)))
      (fun _ h => ⟨h,hq⟩)
  have hK2 : DifferentiableOn ℂ (K z) S :=
    hK.differentiableOn.comp ((differentiableOn_const (c:=z) (s:=S)).prodMk differentiableOn_id)
      (fun _ h => ⟨hz,h⟩)
  have hZDer (q : ℂ) (hq : q ∈ Metric.closedBall w rw) : ‖deriv (fun v => K v q) z‖ ≤ M/rz :=
    varianceContour_cauchy_halfHeight (hK1 q (hW q hq)) hz (fun v hv => hLoc v hv q hq)
  have hWDer : ‖deriv (K z) w‖ ≤ M/rw :=
    varianceContour_cauchy_halfHeight hK2 hw (fun q hq => hLoc z (Metric.mem_closedBall_self hrz.le) q hq)
  have hH := (analyticOnNhd_deriv_prod_first (hS.prod hS) hK).differentiableOn
  have hDerOn : DifferentiableOn ℂ (fun v => deriv (fun q => K q v) z) S :=
    hH.comp ((differentiableOn_const (c:=z) (s:=S)).prodMk differentiableOn_id)
      (fun _ h => ⟨hz,h⟩)
  have hMix : ‖deriv (fun v => deriv (fun q => K q v) z) w‖ ≤ (M/rz)/rw :=
    varianceContour_cauchy_halfHeight hDerOn hw hZDer
  let P := (z.im:ℂ)*Complex.I
  let Q := (w.im:ℂ)*Complex.I
  let a := deriv (fun v => K v w) z
  let b := deriv (K z) w
  let c := deriv (fun v => deriv (fun q => K q v) z) w
  have hP : ‖P‖=|z.im| := by simp [P,Complex.norm_real,Real.norm_eq_abs]
  have hQ : ‖Q‖=|w.im| := by simp [Q,Complex.norm_real,Real.norm_eq_abs]
  change ‖K z w-P*a-Q*b+(P*Q)*c‖ ≤ _
  calc
    _ ≤ ‖K z w‖+‖P*a‖+‖Q*b‖+‖(P*Q)*c‖ :=
      (norm_add_le _ _).trans
        (add_le_add (norm_sub_le _ _ |>.trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    _ ≤ M+|z.im| *(M/rz)+|w.im| *(M/rw)+(|z.im| *|w.im|)*((M/rz)/rw) := by
      rw [norm_mul P a,norm_mul Q b,norm_mul (P*Q) c,norm_mul P Q,hP,hQ]
      exact add_le_add (add_le_add (add_le_add hzw
        (mul_le_mul_of_nonneg_left (hZDer w (Metric.mem_closedBall_self hrw.le)) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hWDer (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hMix (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    _ = _ := by unfold rz rw; field_simp [hz₀.ne',hw₀.ne']; ring

end LevyProbe
