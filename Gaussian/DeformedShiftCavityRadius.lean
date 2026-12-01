module

public import Gaussian.DeformedShiftNativeDerivativeBounds
import Mathlib.Analysis.Complex.Liouville

/-! A smaller Cauchy circle preserves the original horizontal local-law chart. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace LevyProbe

/-- The cavity-square trace inherits the native trace local law on any
circle of radius at most half the spectral height. The radius may also
be constrained by the available horizontal bulk interval. -/
theorem norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le_of_radius
    {n : ℕ} (u w : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z.im ≠ 0) {K R : ℝ} (hK : 0 ≤ K)
    (hR : 0 < R) (hRadius : R ≤ |z.im|/2)
    (hLocal : ∀ v ∈ Metric.sphere z R,
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    ‖normalizedMinorResolventSquareTraceComplex w i z-deriv (deformedFreeStieltjesComplex u t) z‖ ≤
      2*K/((n : ℝ)*|z.im| * R) := by
  let m (v : ℂ) := normalizedMinorResolventTrace w i v.re v.im
  let F := deformedFreeStieltjesComplex u t
  let G (v : ℂ) := m v-F v
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 < |z.im| := abs_pos.mpr hz
  have hHalf (v : ℂ) (hv : v ∈ Metric.closedBall z R) : |z.im|/2 ≤ |v.im| :=
    half_abs_im_le_of_mem_closedBall ((Metric.closedBall_subset_closedBall hRadius) hv)
  have hNe (v : ℂ) (hv : v ∈ Metric.closedBall z R) : v.im ≠ 0 :=
    abs_pos.mp ((half_pos ha).trans_le (hHalf v hv))
  have hP : DifferentiableOn ℂ G (Metric.closedBall z R) := by
    intro v hv
    have h := hNe v hv
    exact ((hasDerivAt_normalizedMinorResolventTrace_complex w i h).differentiableAt.sub
      (differentiableAt_deformedFreeStieltjesComplex hn u ht h)).differentiableWithinAt
  have hD : DiffContOnCl ℂ G (Metric.ball z R) := by
    refine ⟨hP.mono Metric.ball_subset_closedBall,?_⟩
    rw [closure_ball z hR.ne']
    exact hP.continuousOn
  have hCap (v : ℂ) (hv : v ∈ Metric.sphere z R) : ‖G v‖ ≤ K/((n : ℝ)*(|z.im|/2)) :=
    (hLocal v hv).trans (div_le_div_of_nonneg_left hK (mul_pos hN (half_pos ha))
      (mul_le_mul_of_nonneg_left (hHalf v (Metric.sphere_subset_closedBall hv)) hN.le))
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hD hCap
  have hm := hasDerivAt_normalizedMinorResolventTrace_complex w i hz
  have hDeriv := (hm.sub (differentiableAt_deformedFreeStieltjesComplex hn u ht hz).hasDerivAt).deriv
  change deriv G z =
    normalizedMinorResolventSquareTraceComplex w i z-deriv F z at hDeriv
  rw [hDeriv] at h
  refine h.trans_eq ?_
  field_simp [hN.ne',ha.ne',hR.ne']

end LevyProbe
