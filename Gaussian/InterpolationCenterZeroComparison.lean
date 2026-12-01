module

public import Gaussian.InterpolationCenterComparison

/-! A symmetric comparison spectrum supplies the zero-center endpoint bound. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The real part of the trace at the origin controls the mixed GOE center.
No comparison of the imaginary parts of the two boundary values is needed. -/
theorem abs_interpolationCenter_le_of_symmetric_trace
    {T K B η : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : 0 ≤ B) (hη : 0 < η)
    (hSmall : K*T ≤ 1/2) {γ : ℝ → ℝ} (hC : ContinuousOn γ (Icc (0 : ℝ) T))
    (hZero : γ 0 = 0) (m mη empirical : ℝ → ℂ)
    (hDer : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt γ (-(m t).re) t)
    (hTrace : ∀ t ∈ Ioo (0 : ℝ) T, ‖mη t-empirical t‖ ≤ B/η ∧ |(empirical t).re| ≤ B/η)
    (hSpace : ∀ t ∈ Ioo (0 : ℝ) T, ‖m t-mη t‖ ≤ K*(η+|γ t|)) :
    ∀ t ∈ Icc (0 : ℝ) T, |γ t| ≤ 2*T*(2*B/η+K*η) := by
  have hRate (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : |-(m t).re| ≤ K*|γ t|+(2*B/η+K*η) := by
    have hD₀ := (Complex.abs_re_le_norm (m t-mη t)).trans (hSpace t ht)
    have hD₁ := (Complex.abs_re_le_norm (mη t-empirical t)).trans (hTrace t ht).1
    rw [Complex.sub_re] at hD₀ hD₁
    have h := (abs_sub_le (m t).re (mη t).re 0).trans
      (add_le_add hD₀ ((abs_sub_le (mη t).re (empirical t).re 0).trans
        (add_le_add hD₁ (by simpa only [sub_zero] using (hTrace t ht).2))))
    rw [abs_neg]
    simp only [sub_zero] at h
    exact h.trans_eq (by ring)
  intro t ht
  have h := abs_centerDifference_le_of_short_time hT hK
    (B := 2*B/η+K*η) (by positivity) (A := 0) le_rfl hSmall hC
    (by rw [hZero,abs_zero]) hDer hRate t ht
  exact h.trans_eq (by ring)

end LevyProbe
