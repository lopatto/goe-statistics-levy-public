module

public import Gaussian.DeformedShiftFreeStieltjes
public import Gaussian.DeformedShiftCavityDerivativeBounds
public import Gaussian.DeformedShiftSchurNonrealMoments
import Gaussian.ShiftExpectationBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.Matrix.L2OpNorm

/-! Expected cavity-square trace control from the genuine native local law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace LevyProbe

/-- A disk of radius half the absolute spectral height stays clear of the real line. -/
theorem half_abs_im_le_of_mem_closedBall {z v : ℂ} (hv : v ∈ Metric.closedBall z (|z.im|/2)) :
    |z.im|/2 ≤ |v.im| := by
  have hd : ‖z-v‖ ≤ |z.im|/2 := by
    simpa only [dist_eq_norm, norm_sub_rev v z] using Metric.mem_closedBall.mp hv
  have hI := (Complex.abs_im_le_norm (z-v)).trans hd
  have hT : |z.im| ≤ |v.im|+|(z-v).im| := by
    rw [Complex.sub_im]
    have h := abs_add_le v.im (z.im-v.im)
    rw [show v.im+(z.im-v.im) = z.im by ring] at h
    exact h
  linarith only [hI,hT]

/-- The normalized square of the true cavity resolvent. -/
def normalizedMinorResolventSquareTraceComplex {n : ℕ} (w : UpperEntries n) (i : Fin n) (z : ℂ) : ℂ :=
  (minorResolvent w i z.re z.im*minorResolvent w i z.re z.im).trace/(n : ℂ)

theorem measurable_normalizedMinorResolventSquareTraceComplex {n : ℕ} (i : Fin n)
    {z : ℂ} (hz : z.im ≠ 0) :
    Measurable (fun w : UpperEntries n => normalizedMinorResolventSquareTraceComplex w i z) := by
  simp only [normalizedMinorResolventSquareTraceComplex,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  exact (Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun k _ =>
    (measurable_minorResolvent_apply i j k z.re hz).mul (measurable_minorResolvent_apply i k j z.re hz)).div_const _

theorem norm_normalizedMinorResolventSquareTraceComplex_le {n : ℕ} (w : UpperEntries n)
    (i : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    ‖normalizedMinorResolventSquareTraceComplex w i z‖ ≤ (|z.im|⁻¹)^2 := by
  let J := {j : Fin n // j ≠ i}
  let G : Matrix J J ℂ := minorResolvent w i z.re z.im
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hCard : (Fintype.card J : ℝ) ≤ n := by
    exact_mod_cast (show Fintype.card J ≤ n by
      simpa only [J,Fintype.card_fin] using Fintype.card_subtype_le (fun j : Fin n => j ≠ i))
  have hG := opNorm_minorResolvent_le_inv_abs_height w i z.re hz
  unfold normalizedMinorResolventSquareTraceComplex
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hn).2
  calc
    _ ≤ (Fintype.card J : ℝ)*‖G*G‖ := Matrix.norm_trace_le_card_mul_l2_opNorm _
    _ ≤ (n : ℝ)*(|z.im|⁻¹)^2 := by
      apply mul_le_mul hCard _ (norm_nonneg _) hn.le
      rw [pow_two]
      exact (norm_mul_le G G).trans (mul_le_mul hG hG (norm_nonneg _) (by positivity))
    _ = _ := mul_comm _ _

/-- Cauchy's inequality bounds the actual free-convolution derivative on both half-planes. -/
theorem norm_deriv_deformedFreeStieltjesComplex_le {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0) :
    ‖deriv (deformedFreeStieltjesComplex u t) z‖ ≤ 4/|z.im|^2 := by
  let r := |z.im|/2
  have hr : 0 < r := half_pos (abs_pos.mpr hz)
  have hne (v : ℂ) (hv : v ∈ Metric.closedBall z r) : v.im ≠ 0 :=
    abs_pos.mp (hr.trans_le (half_abs_im_le_of_mem_closedBall hv))
  have hd : DifferentiableOn ℂ (deformedFreeStieltjesComplex u t) (Metric.closedBall z r) :=
    fun v hv => (differentiableAt_deformedFreeStieltjesComplex hn u ht (hne v hv)).differentiableWithinAt
  have hD : DiffContOnCl ℂ (deformedFreeStieltjesComplex u t) (Metric.ball z r) := by
    refine ⟨hd.mono Metric.ball_subset_closedBall,?_⟩
    rw [closure_ball z hr.ne']
    exact hd.continuousOn
  have hBound (v : ℂ) (hv : v ∈ Metric.sphere z r) : ‖deformedFreeStieltjesComplex u t v‖ ≤ r⁻¹ := by
    have hv' : v ∈ Metric.closedBall z r := Metric.sphere_subset_closedBall hv
    exact (norm_deformedFreeStieltjesComplex_le_inv_abs_height hn u ht.le (hne v hv')).trans
      ((inv_le_inv₀ (abs_pos.mpr (hne v hv')) hr).2 (half_abs_im_le_of_mem_closedBall hv'))
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hD hBound).trans_eq ?_
  dsimp only [r]
  field_simp [(abs_pos.mpr hz).ne']
  norm_num

/-- The microscopic trace local law on the half-height circle supplies the
native error bound for the cavity-square trace. -/
theorem norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le
    {n : ℕ} (u w : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z.im ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    (hLocal : ∀ v ∈ Metric.sphere z (|z.im|/2),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    ‖normalizedMinorResolventSquareTraceComplex w i z-deriv (deformedFreeStieltjesComplex u t) z‖ ≤
      4*K/((n : ℝ)*|z.im|^2) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRadius : 0 < |z.im|/2 := half_pos (abs_pos.mpr hz)
  have hd := differentiableAt_deformedFreeStieltjesComplex hn u ht hz
  have hD : DifferentiableOn ℂ (deformedFreeStieltjesComplex u t) (Metric.closedBall z (|z.im|/2)) := by
    intro v hv
    exact (differentiableAt_deformedFreeStieltjesComplex hn u ht
      (abs_pos.mp (hRadius.trans_le (half_abs_im_le_of_mem_closedBall hv)))).differentiableWithinAt
  have hb (v : ℂ) (hv : v ∈ Metric.sphere z (|z.im|/2)) :
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*(|z.im|/2)) := (hLocal v hv).trans
    (div_le_div_of_nonneg_left hK (mul_pos hN hRadius)
      (mul_le_mul_of_nonneg_left (half_abs_im_le_of_mem_closedBall (Metric.sphere_subset_closedBall hv)) hN.le))
  refine (norm_normalizedMinorResolventSquareTrace_sub_deriv_le w i hz hd.hasDerivAt hD hb).trans_eq ?_
  field_simp [hN.ne',(abs_pos.mpr hz).ne']
  ring

/-- Taking expectation preserves the cavity-square trace estimate, with a
reciprocal-height bound on the exceptional event. -/
theorem integral_norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le
    {n : ℕ} (u : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z.im ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ v ∈ Metric.sphere z (|z.im|/2),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    (∫ w, ‖normalizedMinorResolventSquareTraceComplex w i z-deriv (deformedFreeStieltjesComplex u t) z‖
      ∂gaussianFrom u t) ≤
        4*K/((n : ℝ)*|z.im|^2) + (5/|z.im|^2)*(gaussianFrom u t).real Gᶜ := by
  let μ := gaussianFrom u t
  let F (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z-
    deriv (deformedFreeStieltjesComplex u t) z
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hF : Measurable F := (measurable_normalizedMinorResolventSquareTraceComplex i hz).sub_const _
  have hGood (w : UpperEntries n) (hw : w ∈ G) : ‖F w‖ ≤ 4*K/((n : ℝ)*|z.im|^2) :=
    norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le u w i ht hz hK (hLocal w hw)
  have hGlob (w : UpperEntries n) : ‖F w‖ ≤ 5/|z.im|^2 := by
    calc
      _ ≤ ‖normalizedMinorResolventSquareTraceComplex w i z‖+‖deriv (deformedFreeStieltjesComplex u t) z‖ := norm_sub_le _ _
      _ ≤ (|z.im|⁻¹)^2+4/|z.im|^2 := add_le_add
        (norm_normalizedMinorResolventSquareTraceComplex_le w i hz)
        (norm_deriv_deformedFreeStieltjesComplex_le (Nat.zero_lt_of_lt i.isLt) u ht hz)
      _ = _ := by field_simp [(abs_pos.mpr hz).ne']; norm_num
  exact integral_le_of_nonneg_of_good_event hF.norm (fun w => norm_nonneg _) hG (by positivity) hGood hGlob

end LevyProbe
