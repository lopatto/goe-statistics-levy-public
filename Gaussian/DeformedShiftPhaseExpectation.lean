module

public import Gaussian.DeformedShiftPhaseTaylor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Passing the exact phase Taylor error through a resolvent-weighted integral. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The weighted first-order phase expansion costs exactly the weighted
second moment of the statistic difference. -/
theorem norm_integral_weighted_phase_sub_linear_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℂ}
    (hZ : Integrable Z μ) {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {D : ℝ} (hD : ∀ w, |X w-Y w| ≤ D) (s : ℝ) :
    let W (X : Ω → ℝ) (w : Ω) := Complex.exp (Complex.ofReal (s*X w)*Complex.I)
    ‖(∫ w, Z w * (W X w-W Y w) ∂μ) -
      ((s : ℂ)*Complex.I) * ∫ w, Z w*Complex.ofReal (X w-Y w)*W Y w ∂μ‖ ≤
      s^2 * ∫ w, ‖Z w‖*(X w-Y w)^2 ∂μ := by
  intro W
  let Δ (w : Ω) := X w-Y w
  let A (w : Ω) := Z w*(W X w-W Y w)
  let B (w : Ω) := Z w*Complex.ofReal (Δ w)*W Y w
  let C (w : Ω) := ‖Z w‖*(Δ w)^2
  have hW (U : Ω → ℝ) (hU : Measurable U) : Measurable (W U) := by
    have h : Measurable (fun w => s*U w) := hU.const_mul s
    unfold W
    fun_prop
  have hW₁ (U : Ω → ℝ) (w : Ω) : ‖W U w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hAI : Integrable A μ := hZ.mul_bdd ((hW X hX).sub (hW Y hY)).aestronglyMeasurable
    (ae_of_all _ fun w => (norm_sub_le _ _).trans_eq (by rw [hW₁, hW₁]))
  have hΔ : Measurable Δ := hX.sub hY
  have hBI : Integrable B μ := by
    have hC : Integrable (fun w => Z w*Complex.ofReal (Δ w)) μ :=
      hZ.mul_bdd (Complex.continuous_ofReal.measurable.comp hΔ).aestronglyMeasurable
        (ae_of_all _ fun w => by simpa only [Complex.norm_real, Real.norm_eq_abs, Δ] using hD w)
    exact hC.mul_bdd (hW Y hY).aestronglyMeasurable (ae_of_all _ fun w => (hW₁ _ w).le)
  have hCI : Integrable C μ := by
    refine (hZ.norm.mul_const (D^2)).mono'
      (hZ.aestronglyMeasurable.norm.mul (hΔ.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun w => ?_)
    change ‖‖Z w‖*(Δ w)^2‖ ≤ ‖Z w‖*D^2
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Δ w)) (hD w) 2
  change ‖(∫ w, A w ∂μ) - ((s : ℂ)*Complex.I)*(∫ w, B w ∂μ)‖ ≤ s^2*∫ w, C w ∂μ
  rw [← integral_const_mul, ← integral_sub hAI (hBI.const_mul _), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hCI.const_mul _) (ae_of_all _ fun w => ?_)
  have hEq : A w-((s : ℂ)*Complex.I)*B w =
      Z w*(W X w-W Y w-Complex.ofReal (s*Δ w)*Complex.I*W Y w) := by
    dsimp only [A,B]
    push_cast
    ring
  rw [hEq, norm_mul]
  calc
    _ ≤ ‖Z w‖*(s^2*(Δ w)^2) :=
      mul_le_mul_of_nonneg_left (norm_exp_shiftPhase_sub_base_sub_linear_le s (X w) (Y w))
        (norm_nonneg _)
    _ = _ := by dsimp only [C]; ring

end LevyProbe
