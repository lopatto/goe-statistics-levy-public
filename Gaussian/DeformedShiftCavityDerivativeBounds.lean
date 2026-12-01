module

public import Gaussian.DeformedShiftCavitySpectral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Cauchy differentiation of the local-law error for the true cavity trace. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory

namespace LevyProbe

/-- Cauchy's estimate turns a uniform minor-trace error on the radius-half-height
circle into the corresponding squared-resolvent trace error. -/
theorem norm_normalizedMinorResolventSquareTrace_sub_deriv_le
    {n : ℕ} (w : UpperEntries n) (i : Fin n) {z : ℂ} (hz : z.im ≠ 0)
    {m : ℂ → ℂ} {m' : ℂ} (hM : HasDerivAt m m' z)
    (hMd : DifferentiableOn ℂ m (Metric.closedBall z (|z.im|/2)))
    {δ : ℝ} (hδ : ∀ v ∈ Metric.sphere z (|z.im|/2),
      ‖normalizedMinorResolventTrace w i v.re v.im-m v‖ ≤ δ) :
    ‖(minorResolvent w i z.re z.im*minorResolvent w i z.re z.im).trace/(n : ℂ)-m'‖ ≤
      2*δ/|z.im| := by
  let r := |z.im|/2
  let F (v : ℂ) := normalizedMinorResolventTrace w i v.re v.im-m v
  have habs : 0 < |z.im| := abs_pos.mpr hz
  have hr : 0 < r := half_pos habs
  have hz' (v : ℂ) (hv : v ∈ Metric.closedBall z r) : v.im ≠ 0 := by
    intro h
    have hd : ‖v-z‖ ≤ r := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hv
    have hI := (Complex.abs_im_le_norm (v-z)).trans hd
    rw [Complex.sub_im,h,zero_sub,abs_neg] at hI
    change |z.im| ≤ |z.im|/2 at hI
    linarith only [habs,hI]
  have hFd : DifferentiableOn ℂ F (Metric.closedBall z r) := by
    have hN : DifferentiableOn ℂ (fun v : ℂ => normalizedMinorResolventTrace w i v.re v.im)
        (Metric.closedBall z r) := fun v hv =>
      (hasDerivAt_normalizedMinorResolventTrace_complex w i (hz' v hv)).differentiableAt.differentiableWithinAt
    exact hN.sub hMd
  have hFC : DiffContOnCl ℂ F (Metric.ball z r) := by
    refine ⟨hFd.mono Metric.ball_subset_closedBall,?_⟩
    rw [closure_ball z hr.ne']
    exact hFd.continuousOn
  have hFz : HasDerivAt F ((minorResolvent w i z.re z.im*minorResolvent w i z.re z.im).trace/(n : ℂ)-m') z :=
    (hasDerivAt_normalizedMinorResolventTrace_complex w i hz).sub hM
  rw [← hFz.deriv]
  have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hFC hδ
  refine he.trans_eq ?_
  dsimp only [r]
  ring

end LevyProbe
