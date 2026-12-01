module

public import Gaussian.DeformedShiftNativeDerivativeBounds
public import Gaussian.ShiftDividedDifferenceError
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Uniform local-law control of the differentiated two-height divided difference in LSY (6.96). -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

private theorem abs_im_le_abs_im_add_norm_sub (z v : ℂ) : |z.im| ≤ |v.im|+‖z-v‖ := by
  have h := abs_add_le v.im (z.im-v.im)
  rw [show v.im+(z.im-v.im) = z.im by ring, ← Complex.sub_im] at h
  exact h.trans (add_le_add le_rfl (Complex.abs_im_le_norm (z-v)))

/-- The local Stieltjes error controls the differentiated divided difference
with one inverse height at the first parameter and two at the second. A
single half-height disk estimate handles both the diagonal and separated regimes. -/
theorem norm_deriv_dividedDifference_le_of_local_height_bound
    {f : ℂ → ℂ} {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z')
    (hf : ∀ v : ℂ, v.im ≠ 0 → DifferentiableAt ℂ f v)
    {E : ℝ} (hE : 0 ≤ E) (hfz : ‖f z‖ ≤ E/|z.im|)
    (hLoc : ∀ v ∈ Metric.closedBall z' (|z'.im|/2), ‖f v‖ ≤ E/|v.im|) :
    ‖deriv (fun v => (f z-f v)/(z-v)) z'‖ ≤ 80*E/(|z.im| * |z'.im|^2) := by
  let a := |z.im|
  let b := |z'.im|
  let d := ‖z-z'‖
  let S := Metric.closedBall z' (b/2)
  have ha : 0 < a := abs_pos.mpr hz
  have hb : 0 < b := abs_pos.mpr hz'
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hb₂ : 0 < b/2 := half_pos hb
  have hb₄ : 0 < b/4 := by positivity
  have h₁ (q : ℂ) (hq : q ∈ S) : q.im ≠ 0 :=
    abs_pos.mp (hb₂.trans_le (half_abs_im_le_of_mem_closedBall hq))
  have h₂ (q : ℂ) (hq : q ∈ S) : ‖f q‖ ≤ E/(b/2) := (hLoc q hq).trans
    (div_le_div_of_nonneg_left hE hb₂ (half_abs_im_le_of_mem_closedBall hq))
  have hDisk (q : ℂ) {r : ℝ} (hr : 0 < r) (hq : Metric.closedBall q r ⊆ S) :
      DiffContOnCl ℂ f (Metric.ball q r) := by
    have hDiff : DifferentiableOn ℂ f (Metric.closedBall q r) := fun v hv =>
      (hf v (h₁ v (hq hv))).differentiableWithinAt
    refine ⟨hDiff.mono Metric.ball_subset_closedBall,?_⟩
    rw [closure_ball q hr.ne']
    exact hDiff.continuousOn
  have hf' : ‖deriv f z'‖ ≤ 4*E/b^2 := by
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hb₂ (hDisk z' hb₂ Subset.rfl)
      (fun v hv => h₂ v (Metric.sphere_subset_closedBall hv))).trans_eq ?_
    field_simp [hb.ne']
    norm_num
  change ‖deriv (fun v => (f z-f v)/(z-v)) z'‖ ≤ 80*E/(a*b^2)
  by_cases hClose : d ≤ b/4
  · have hball : Metric.closedBall z' d ⊆ S := Metric.closedBall_subset_closedBall (by linarith only [hClose,hb])
    have ho : IsOpen {v : ℂ | v.im ≠ 0} :=
      Complex.continuous_im.isOpen_preimage _ isClosed_singleton.isOpen_compl
    have hDiff : DifferentiableOn ℂ f {v : ℂ | v.im ≠ 0} := fun v hv => (hf v hv).differentiableWithinAt
    have hF (v : ℂ) (hv : v ∈ Metric.closedBall z' d) : DifferentiableAt ℂ (deriv f) v :=
      ((hDiff.analyticOnNhd ho) v (h₁ v (hball hv))).deriv.differentiableAt
    have hB (v : ℂ) (hv : v ∈ Metric.closedBall z' d) : ‖deriv (deriv f) v‖ ≤ 64*E/b^3 := by
      have hIncl : Metric.closedBall v (b/4) ⊆ S := by
        intro q hq
        apply Metric.mem_closedBall.2
        have hdist := dist_triangle q v z'
        linarith only [hdist,Metric.mem_closedBall.1 hq,Metric.mem_closedBall.1 hv,hClose]
      have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hb₄ (hDisk v hb₄ hIncl)
        (fun q hq => h₂ q (hIncl (Metric.sphere_subset_closedBall hq)))
      rw [show iteratedDeriv 2 f = deriv (deriv f) by rw [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]] at h
      norm_num at h
      refine h.trans_eq ?_
      field_simp [hb.ne']
      ring
    have hC := norm_deriv_dividedDifference_le_of_norm_secondDeriv_le hne
      (fun v hv => hf v (h₁ v (hball hv))) hF hB
    have hab : a ≤ 5*b/4 := by linarith only [abs_im_le_abs_im_add_norm_sub z z',hClose]
    refine hC.trans ((div_le_div_iff₀ (by positivity : 0 < b^3) (by positivity : 0 < a*b^2)).2 ?_)
    have hPos : 0 ≤ 64*E*b^2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hab hPos]
  · have hDb : b ≤ 4*d := by linarith only [lt_of_not_ge hClose]
    have hDa : a ≤ 5*d := by linarith only [abs_im_le_abs_im_add_norm_sub z z',hDb]
    have hbSq : b^2/16 ≤ d^2 := by
      have h := pow_le_pow_left₀ hb.le hDb 2
      nlinarith only [h]
    have hab : a*b/20 ≤ d^2 := by
      have h := mul_le_mul hDa hDb hb.le (by positivity : 0 ≤ 5*d)
      nlinarith only [h]
    have hfz' := hLoc z' (Metric.mem_closedBall_self hb₂.le)
    have hN : ‖f z-f z'-(z-z')*deriv f z'‖ ≤ E/a+E/b+d*(4*E/b^2) := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hfz hfz')) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hf' hd.le
    have hA₁ : (E/a)/d^2 ≤ 16*E/(a*b^2) := by
      refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ E/a) (by positivity : 0 < b^2/16) hbSq).trans_eq ?_
      field_simp [ha.ne',hb.ne']
    have hA₂ : (E/b)/d^2 ≤ 20*E/(a*b^2) := by
      refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ E/b) (by positivity : 0 < a*b/20) hab).trans_eq ?_
      field_simp [ha.ne',hb.ne']
    have hA₃ : (4*E/b^2)/d ≤ 20*E/(a*b^2) := by
      refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*E/b^2) (by positivity : 0 < a/5)
        (by linarith only [hDa] : a/5 ≤ d)).trans_eq ?_
      field_simp [ha.ne',hb.ne']
      ring
    rw [deriv_dividedDifference_eq_taylorRemainder (hf z' hz') hne,norm_div,norm_pow]
    refine (div_le_div_of_nonneg_right hN (sq_nonneg d)).trans ?_
    calc
      _ = (E/a)/d^2+(E/b)/d^2+(4*E/b^2)/d := by field_simp [ha.ne',hb.ne',hd.ne']
      _ ≤ 16*E/(a*b^2)+20*E/(a*b^2)+20*E/(a*b^2) := add_le_add (add_le_add hA₁ hA₂) hA₃
      _ ≤ 80*E/(a*b^2) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith only [hE]) (by positivity)

end LevyProbe
