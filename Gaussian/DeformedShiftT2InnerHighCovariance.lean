module

public import Gaussian.DeformedShiftHighDeletion
public import Gaussian.DeformedShiftHolomorphicCovariance
public import Gaussian.ShiftCauchySchwarz
import Gaussian.DeformedShiftNativeDerivativeBounds
import Gaussian.GOEConditioning
import Mathlib.Analysis.Complex.Liouville

/-! The true inner T2 deletion covariance and its derivative above the
low stochastic strip, for the actual square-integrable outer Schur weight. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The squared deletion moment controls the actual covariance even
under an unbounded square-integrable outer Schur tilt. -/
theorem norm_deformedShiftComplexDeletionCovariance_le_root_moments
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {W : UpperEntries n → ℂ} (hW : MemLp W 2 μ) {z : ℂ} (hz : z.im ≠ 0) :
    let D := deformedShiftDeletionTrace i z
    ‖deformedShiftComplexDeletionCovariance μ i W z‖ ≤
      Real.sqrt (∫ w, ‖W w‖^2 ∂μ)*Real.sqrt (∫ w, ‖D w-(∫ v, D v ∂μ)‖^2 ∂μ) := by
  intro D
  have hD : MemLp D 2 μ := (memLp_const (2/|z.im| : ℝ)).of_le
    (measurable_deformedShiftDeletionTrace i hz).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact norm_deformedShiftDeletionTrace_le i hz w)
  unfold deformedShiftComplexDeletionCovariance
  exact norm_integral_le_sqrt_integral_sq_mul_of_bound hW (hD.sub (memLp_const _))
    (ae_of_all _ fun w => (norm_mul (W w) (D w-(∫ v, D v ∂μ))).le)

/-- The actual high-height inner covariance is small uniformly in both
signs and every real energy, and Cauchy's estimate adds one inverse
height power to its derivative. -/
theorem eventually_norm_deformedShiftComplexDeletionCovariance_deriv_le_high
    {h : ℝ} (hh : 0 < h) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n)
      (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0) (i : Fin n) (t : ℝ),
      0 < t → t ≤ min 1 (min h (h^2/4)) →
      ∀ (W : UpperEntries n → ℂ), Measurable W → MemLp W 2 (gaussianFrom u t) →
      let μ := gaussianFrom u t
      let F := deformedShiftComplexDeletionCovariance μ i W
      let B := Real.sqrt (∫ w, ‖W w‖^2 ∂μ)
      (∀ z : ℂ, 2*h ≤ |z.im| → ‖F z‖ ≤ C*B/(Real.sqrt n*|z.im| *Real.sqrt |z.im|)) ∧
        (∀ z : ℂ, 4*h ≤ |z.im| → ‖deriv F z‖ ≤ 8*C*B/(Real.sqrt n*|z.im|^2*Real.sqrt |z.im|)) := by
  obtain ⟨A,hA,hHigh⟩ := eventually_integral_norm_sq_centered_deformedShift_deletionTrace_le_of_large_height hh
  refine ⟨Real.sqrt A,Real.sqrt_pos.mpr hA,?_⟩
  filter_upwards [hHigh] with n hHigh
  intro u hu i t ht htHi W hW hW₂ μ F B
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hF (z : ℂ) (hz : 2*h ≤ |z.im|) : ‖F z‖ ≤ Real.sqrt A*B/(Real.sqrt n*|z.im| *Real.sqrt |z.im|) := by
    let a := |z.im|
    have ha : 0 < a := (mul_pos (by norm_num) hh).trans_le hz
    have hz₀ := abs_pos.mp ha
    have hDel := hHigh u hu i t ht htHi z hz
    dsimp only at hDel
    simp_rw [← deformedShiftDeletionTrace_eq_normalized] at hDel
    have h := norm_deformedShiftComplexDeletionCovariance_le_root_moments (μ := μ) i hW₂ hz₀
    dsimp only at h
    refine (h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDel) hB)).trans_eq ?_
    rw [show a^3 = a^2*a by ring, Real.sqrt_div hA.le, Real.sqrt_mul hN.le,
      Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le]
    ring
  refine ⟨hF,?_⟩
  intro z hz
  let a := |z.im|
  let r := a/2
  have ha : 0 < a := (mul_pos (by norm_num) hh).trans_le hz
  have hr : 0 < r := half_pos ha
  have hf : 2*h ≤ r := by unfold r a; linarith only [hz]
  have hHalf (v : ℂ) (hv : v ∈ Metric.closedBall z r) : r ≤ |v.im| :=
    half_abs_im_le_of_mem_closedBall hv
  have hNreal (v : ℂ) (hv : v ∈ Metric.closedBall z r) : v.im ≠ 0 :=
    abs_pos.mp (hr.trans_le (hHalf v hv))
  have hDiff := differentiableOn_deformedShiftComplexDeletionCovariance_of_integrable_weight (μ := μ)
    i hW (hW₂.integrable (by norm_num))
  have hD' : DifferentiableOn ℂ F (Metric.closedBall z r) := fun v hv =>
    (hDiff v (hNreal v hv)).mono (fun x hx => hNreal x hx)
  have hC' : DiffContOnCl ℂ F (Metric.ball z r) := by
    refine ⟨hD'.mono Metric.ball_subset_closedBall,?_⟩
    rw [closure_ball z hr.ne']
    exact hD'.continuousOn
  have hEdge (v : ℂ) (hv : v ∈ Metric.sphere z r) : ‖F v‖ ≤
      (4*Real.sqrt A*B)/(Real.sqrt n*a*Real.sqrt a) := by
    have hV := hHalf v (Metric.sphere_subset_closedBall hv)
    have hSqrt : Real.sqrt a/2 ≤ Real.sqrt |v.im| := by
      refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1 ?_
      rw [div_pow,Real.sq_sqrt ha.le,Real.sq_sqrt (abs_nonneg _)]
      exact (by unfold r; linarith only [ha] : a/2^2 ≤ r).trans hV
    have hProd : (Real.sqrt n*a*Real.sqrt a)/4 ≤ Real.sqrt n*|v.im| *Real.sqrt |v.im| := by
      calc
        _ = (Real.sqrt n*r)*(Real.sqrt a/2) := by unfold r; ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hV (Real.sqrt_nonneg _)) hSqrt
          (by positivity) (by positivity)
    refine (hF v (hf.trans hV)).trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hProd).trans_eq ?_)
    ring
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hC' hEdge).trans_eq ?_
  unfold r a
  ring

end LevyProbe
