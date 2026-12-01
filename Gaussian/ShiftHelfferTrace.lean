module

public import Gaussian.ShiftHelfferFull
public import Gaussian.Subordination
public import Comparison.SingleSiteResolvent

/-! The Helffer–Sjöstrand formula for the manuscript's finite matrix resolvent. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff Matrix

namespace LevyProbe

/-- The unnormalized resolvent trace is the sum of the exact scalar poles. -/
theorem trace_resolventMatrix_eq_sum_helfferScalarResolvent
    {n : ℕ} (w : UpperEntries n) (E η : ℝ) :
    Matrix.trace (resolventMatrix w E η) =
      ∑ i, helfferScalarResolvent (eigenvalue w i) E η := by
  by_cases hn : n = 0
  · subst n
    simp [Matrix.trace]
  · have hN : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    apply (div_left_inj₀ hN).mp
    change traceResolvent w E η =
      (∑ i, helfferScalarResolvent (eigenvalue w i) E η) / (n : ℂ)
    rw [traceResolvent_eq_stieltjesVector, stieltjesVector, Fintype.card_fin, div_eq_mul_inv,
      mul_comm ((n : ℂ)⁻¹)]
    simp only [helfferScalarResolvent, sub_add_eq_sub_sub]

/-- The scalar representation summed over the eigenvalues with multiplicity. -/
theorem integral_helfferDbarTwice_mul_trace_resolventMatrix
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e₀ : ℝ} (he₀ : 0 < e₀) (hflat : ∀ y ∈ Set.Ioo (-e₀) e₀, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) {n : ℕ} (w : UpperEntries n) :
    (∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2 *
      Matrix.trace (resolventMatrix w p.1 p.2)) =
      Complex.ofReal (2 * Real.pi * ∑ i, f (eigenvalue w i)) := by
  simp_rw [trace_resolventMatrix_eq_sum_helfferScalarResolvent, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ =>
    integrable_helfferDbarTwice_mul_resolvent hf hχ hfs hχs he₀ hflat (eigenvalue w i))]
  simp_rw [integral_helfferDbarTwice_resolvent hf hχ hfs hχs he₀ hflat heven]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum]

end LevyProbe
