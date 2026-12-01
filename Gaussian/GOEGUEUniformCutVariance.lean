module

public import Gaussian.GOEGUEBulkVariance
public import Gaussian.GOEGUEVarianceReflection
import Gaussian.GOECentralLabelProbability
import Mathlib.Data.Nat.Log

/-! Logarithmic GUE count variance throughout the full oscillatory cut region. -/

@[expose] public section

noncomputable section

open Matrix Set

namespace LevyProbe

/-- The variance trace is bounded by an affine function of the natural logarithm
at every oscillator cut whose potential exceeds a fixed multiple of the turning scale. -/
theorem exists_trace_hermiteRestrictionGram_Iio_variance_le_of_turning : ∃ A ≥ 0, ∃ B ≥ 0,
    ∀ n : ℕ, 4 ≤ n → ∀ a : ℝ,
      4 * (2 * (n : ℝ) + 1) ^ (1 / 3 : ℝ) ≤ hermiteModePotential n a →
      let G := hermiteRestrictionGram n (Iio a)
      (G * (1 - G)).trace ≤ A + B * Real.log n := by
  obtain ⟨CB, hCB, hBulk⟩ := exists_trace_hermiteRestrictionGram_Iio_bulk_variance_le
  obtain ⟨CE, hCE, hEdge⟩ := exists_trace_hermiteRestrictionGram_Iio_edge_variance_le
  let C := max CB CE
  have hC : 0 ≤ C := hCB.trans (le_max_left _ _)
  have hL₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * (1 + Real.log 3 / Real.log 2), by positivity, C / Real.log 2, by positivity, ?_⟩
  intro n hn a ha G
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hN : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hLog : (Nat.log 2 (2 * n + 1) : ℝ) ≤ (Real.log 3 + Real.log n) / Real.log 2 := by
    refine (natLog_two_cast_le (show 0 < 2 * n + 1 by omega)).trans ?_
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ hL₂.le
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hN.ne']
    exact Real.log_le_log (by positivity) (by linarith only [hn₁])
  have hAt : (G * (1 - G)).trace ≤ C * (1 + (Nat.log 2 (2 * n + 1) : ℝ)) := by
    by_cases hCentral : |a| ≤ Real.sqrt (2 * (n : ℝ) + 1) / 4
    · refine (hBulk n hn a hCentral).trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) hC)
      gcongr
      omega
    · have hPos : Real.sqrt (2 * (n : ℝ) + 1) / 4 ≤ |a| := (lt_of_not_ge hCentral).le
      have hPot : hermiteModePotential n |a| = hermiteModePotential n a := by
        unfold hermiteModePotential
        rw [sq_abs]
      have h := hEdge n hn |a| hPos (hPot.symm ▸ ha)
      change (hermiteRestrictionGram n (Iio |a|) *
        (1 - hermiteRestrictionGram n (Iio |a|))).trace ≤ CE * (1 + (Nat.log 2 (2 * n + 1) : ℝ)) at h
      have h' : (G * (1 - G)).trace ≤ CE * (1 + (Nat.log 2 (2 * n + 1) : ℝ)) := by
        dsimp [G]
        rcases le_total 0 a with hNonneg | hNonpos
        · rwa [abs_of_nonneg hNonneg] at h
        · rwa [abs_of_nonpos hNonpos, trace_hermiteRestrictionGram_Iio_neg_variance] at h
      exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine hAt.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hLog 1) hC).trans_eq ?_)
  ring

end LevyProbe
