module

public import Gaussian.GOELoopNormalized
public import Gaussian.GOECovarianceBounds
public import Local.BulkSpectralVariation

/-! Centering the normalized GOE loop equation at its deterministic semicircle root. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix

namespace LevyProbe

/-- The normalized resolvent square trace is integrable at every positive height. -/
theorem integrable_normalizedResolventSquareTrace_goe {n : ℕ} (E : ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun w : UpperEntries n => normalizedResolventSquareTrace w E η) (goe n) := by
  let G (w : UpperEntries n) := resolventMatrix w E η
  have hGm (i j : Fin n) : Measurable (fun w => G w i j) :=
    (continuous_resolventEntry i j E η hη.ne').measurable
  have hpair (i j : Fin n) : Integrable (fun w => G w i j * G w j i) (goe n) := by
    refine (integrable_const (η⁻¹ * η⁻¹)).mono'
      ((hGm i j).mul (hGm j i)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [norm_mul]
    exact mul_le_mul (norm_resolventEntry_le_inv_height w i j E hη)
      (norm_resolventEntry_le_inv_height w j i E hη) (norm_nonneg _) (inv_nonneg.mpr hη.le)
  change Integrable (fun w => (∑ i, ∑ j, G w i j * G w j i) / (n : ℂ)) (goe n)
  exact (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hpair i j)).div_const _

/-- The squared normalized Stieltjes discrepancy is integrable at positive heights. -/
theorem integrable_traceResolvent_sub_const_sq_goe {n : ℕ} (hn : 0 < n)
    (E : ℝ) {η : ℝ} (hη : 0 < η) (m₀ : ℂ) :
    Integrable (fun w : UpperEntries n => (traceResolvent w E η - m₀)^2) (goe n) := by
  have hmM : Measurable (fun w : UpperEntries n => traceResolvent w E η) := by
    change Measurable (fun w : UpperEntries n => (∑ i, resolventEntry w i i E η) / (n : ℂ))
    exact (Finset.measurable_sum _ (fun i _ =>
      (continuous_resolventEntry i i E η hη.ne').measurable)).div_const _
  refine (integrable_const ((η⁻¹ + ‖m₀‖)^2)).mono'
    ((hmM.sub_const m₀).pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le (traceResolvent w E η) m₀).trans
      (add_le_add (norm_traceResolvent_le_inv_height hn w E η hη) le_rfl)) 2

/-- The deterministic Stieltjes root factors the centered GOE loop equation.
The characteristic weight remains in the original probability law. -/
theorem goe_resolvent_loop_covariance {n : ℕ} (hn : 0 < n) (E : ℝ) {η : ℝ} (hη : 0 < η)
    {m₀ : ℂ} (hRoot : 1 + ((E : ℂ) + (η : ℂ) * Complex.I) * m₀ + m₀^2 = 0)
    {W : UpperEntries n → ℂ} {D : UpperIndex n → UpperEntries n → ℂ}
    (hW : Measurable W) (hD : ∀ k, Measurable (D k))
    (hWb : ∀ w, ‖W w‖ ≤ 1) {M' : ℝ} (hD' : ∀ k w, ‖D k w‖ ≤ M')
    (hDiff : ∀ k w t, HasDerivAt (fun s => W (Function.update w k s))
      (D k (Function.update w k t)) t) :
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    let m (w : UpperEntries n) := traceResolvent w E η
    let X (w : UpperEntries n) := m w - m₀
    let V (w : UpperEntries n) := normalizedResolventSquareTrace w E η
    (z + 2 * m₀) * complexBilinearCovariance (goe n) W m =
      -complexBilinearCovariance (goe n) W (fun w => X w^2) -
        (n : ℂ)⁻¹ * complexBilinearCovariance (goe n) W V +
        ((n : ℂ)^2)⁻¹ * ∫ w, goeResolventLoopResponse D w E η ∂goe n := by
  intro z m X V
  let μ := goe n
  let b := z + 2 * m₀
  let c := (n : ℂ)⁻¹
  let R := ((n : ℂ)^2)⁻¹ * ∫ w, goeResolventLoopResponse D w E η ∂μ
  have hmM : Measurable m := by
    change Measurable (fun w : UpperEntries n => (∑ i, resolventEntry w i i E η) / (n : ℂ))
    exact (Finset.measurable_sum _ (fun i _ =>
      (continuous_resolventEntry i i E η hη.ne').measurable)).div_const _
  have hm (w : UpperEntries n) : ‖m w‖ ≤ η⁻¹ := norm_traceResolvent_le_inv_height hn w E η hη
  have hmI : Integrable m μ :=
    (integrable_const (η⁻¹)).mono' hmM.aestronglyMeasurable (ae_of_all _ hm)
  have hXI : Integrable X μ := hmI.sub (integrable_const m₀)
  have hX₂I : Integrable (fun w => X w ^ 2) μ :=
    integrable_traceResolvent_sub_const_sq_goe hn E hη m₀
  have hVI : Integrable V μ := integrable_normalizedResolventSquareTrace_goe E hη
  have hWX : Integrable (fun w => W w * X w) μ :=
    hXI.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hWX₂ : Integrable (fun w => W w * X w^2) μ :=
    hX₂I.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hWV : Integrable (fun w => W w * V w) μ :=
    hVI.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hP (w : UpperEntries n) : 1 + z * m w + m w^2 + c * V w =
      b * X w + X w ^ 2 + c * V w := by
    dsimp only [b, X]
    linear_combination hRoot
  have hWeightedEq (w : UpperEntries n) :
      (1 + z * m w + m w^2 + c * V w) * W w =
        b * (W w * X w) + W w * X w ^ 2 + c * (W w * V w) := by
    rw [hP]
    ring
  have hWeighted := integral_goe_resolvent_loop_normalized hn E hη hW hD hWb hD' hDiff
  change (∫ w, (1 + z * m w + m w^2 + c * V w) * W w ∂μ) = R at hWeighted
  simp_rw [hWeightedEq] at hWeighted
  have hWXsum : Integrable (fun w => b * (W w * X w) + W w * X w ^ 2) μ :=
    (hWX.const_mul b).add hWX₂
  rw [integral_add hWXsum (hWV.const_mul c),
    integral_add (hWX.const_mul b) hWX₂, integral_const_mul, integral_const_mul] at hWeighted
  have hUnweighted := integral_goe_resolvent_loop_normalized hn E hη
    (W := fun _ => 1) (D := fun _ _ => 0) measurable_const (fun _ => measurable_const)
    (fun _ => norm_one.le) (fun _ _ => norm_zero.le) (fun _ _ t => hasDerivAt_const t (1 : ℂ))
  have hPlain : (∫ w, 1 + z * m w + m w^2 + c * V w ∂μ) = 0 := by
    simpa only [goeResolventLoopResponse, mul_one, mul_zero, Finset.sum_const_zero, integral_zero]
      using hUnweighted
  simp_rw [hP] at hPlain
  have hXsum : Integrable (fun w => b * X w + X w ^ 2) μ := (hXI.const_mul b).add hX₂I
  rw [integral_add hXsum (hVI.const_mul c),
    integral_add (hXI.const_mul b) hX₂I, integral_const_mul, integral_const_mul] at hPlain
  have hCenter : complexBilinearCovariance μ W X = complexBilinearCovariance μ W m :=
    complexBilinearCovariance_sub_const_right hmI hW hWb m₀
  change b * complexBilinearCovariance μ W m =
    -complexBilinearCovariance μ W (fun w => X w ^ 2) -
      c * complexBilinearCovariance μ W V + R
  rw [← hCenter]
  unfold complexBilinearCovariance
  linear_combination hWeighted - (∫ w, W w ∂μ) * hPlain

end LevyProbe
