module

public import Gaussian.GOELoopSpectral
public import Reduction.SpectrumMeasurability

/-! The weighted empirical Stieltjes transform in the GOE loop response. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- The empirical Stieltjes transform with a scalar spectral weight. -/
def weightedEmpiricalStieltjes {n : ℕ} (g : ℝ → ℂ)
    (w : UpperEntries n) (E η : ℝ) : ℂ :=
  (∑ i, g (eigenvalue w i) * helfferScalarResolvent (eigenvalue w i) E η) / (n : ℂ)

theorem measurable_weightedEmpiricalStieltjes {n : ℕ} {g : ℝ → ℂ} (hg : Measurable g)
    (E η : ℝ) :
    Measurable (fun w : UpperEntries n => weightedEmpiricalStieltjes g w E η) := by
  have hp : Measurable (fun a : ℝ => helfferScalarResolvent a E η) := by
    unfold helfferScalarResolvent
    fun_prop
  unfold weightedEmpiricalStieltjes
  exact (Finset.measurable_sum _ (fun i _ =>
    (hg.comp (measurable_eigenvalue i)).mul (hp.comp (measurable_eigenvalue i)))).div_const _

theorem norm_weightedEmpiricalStieltjes_le {n : ℕ} (hn : 0 < n)
    {g : ℝ → ℂ} {C : ℝ} (hC : ∀ a, ‖g a‖ ≤ C) (w : UpperEntries n)
    (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ‖weightedEmpiricalStieltjes g w E η‖ ≤ C * |η|⁻¹ := by
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold weightedEmpiricalStieltjes
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hN).2
  calc
    _ ≤ ∑ i : Fin n, ‖g (eigenvalue w i) * helfferScalarResolvent (eigenvalue w i) E η‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, C * |η|⁻¹ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hC _) (norm_helfferScalarResolvent_le_inv_height _ _ hη)
        (norm_nonneg _) hC₀
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem integrable_weightedEmpiricalStieltjes_goe {n : ℕ} (hn : 0 < n)
    {g : ℝ → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ a, ‖g a‖ ≤ C)
    (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Integrable (fun w : UpperEntries n => weightedEmpiricalStieltjes g w E η) (goe n) :=
  (integrable_const (C * |η|⁻¹)).mono'
    (measurable_weightedEmpiricalStieltjes hg E η).aestronglyMeasurable
    (ae_of_all _ fun w => norm_weightedEmpiricalStieltjes_le hn hC w E hη)

/-- Evaluating the directional derivative of an exponential statistic
spectrally produces the exact weighted Stieltjes loop response. -/
theorem goeResolventLoopResponse_eq_weightedEmpiricalStieltjes {n : ℕ} (hn : 0 < n)
    (D : UpperIndex n → UpperEntries n → ℂ) (W : UpperEntries n → ℂ)
    (g : ℝ → ℂ) (s : ℝ) (w : UpperEntries n) (E η : ℝ)
    (hD : ∀ k : UpperIndex n, D k w = (if k.val.1 = k.val.2 then 1 else 2) *
      (Complex.I * (s : ℂ) * W w) *
      realSymmetricSpectralMultiplier w (fun i => g (eigenvalue w i)) k.val.1 k.val.2) :
    goeResolventLoopResponse D w E η =
      (2 * Complex.I * (s : ℂ) * (n : ℂ)) * (W w * weightedEmpiricalStieltjes g w E η) := by
  rw [goeResolventLoopResponse_eq_spectral D w E η _ _ hD]
  unfold weightedEmpiricalStieltjes
  have hN : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hN]

end LevyProbe
