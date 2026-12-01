module

public import Gaussian.FiniteVectorSpectralMeasure
public import Gaussian.PoissonHeightComparisons

/-! Initial recentering by the native fixed-rank location retains its Poisson column. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- Recenter a physical bulk location within the given reference column
at heights at least the original bulk radius. -/
theorem stieltjesVector_centerColumn_bounds_of_shift
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {E G H U c : ℝ}
    (hG : 0 < G) (hE : |E| ≤ G)
    (hUpper : ∀ η ≥ G, (stieltjesVector x ⟨0,η⟩).im ≤ U)
    (hLower : ∀ η ∈ Icc G H, c ≤ (stieltjesVector x ⟨0,η⟩).im) :
    let X := fun j => x j-E
    (∀ η ≥ G, (stieltjesVector X ⟨0,η⟩).im ≤ 3*U) ∧
      ∀ η ∈ Icc G H, c/3 ≤ (stieltjesVector X ⟨0,η⟩).im := by
  intro X
  let μ := finiteVectorSpectralMeasure x
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_finiteVectorSpectralMeasure hn x
  have hEq (η : ℝ) :
      stieltjesVector X ⟨0,η⟩ = stieltjesVector x ⟨E,η⟩ := by
    unfold stieltjesVector
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    apply congrArg Inv.inv
    apply Complex.ext <;> simp [X,Complex.sub_re,Complex.sub_im]
  refine ⟨?_,?_⟩
  · intro η hη
    have hP := im_spectralMeasureStieltjes_le_three_at_shift μ (hG.trans_le hη)
      (E := E) (A := 0) (by simpa only [sub_zero] using hE.trans hη)
    rw [show μ = finiteVectorSpectralMeasure x from rfl,
      spectralMeasureStieltjes_finiteVector_eq_stieltjesVector,
      spectralMeasureStieltjes_finiteVector_eq_stieltjesVector,← hEq] at hP
    exact hP.trans (mul_le_mul_of_nonneg_left (hUpper η hη) (by norm_num))
  · intro η hη
    have hP := im_spectralMeasureStieltjes_le_three_at_shift μ (hG.trans_le hη.1)
      (E := 0) (A := E) (by simpa only [zero_sub,abs_neg] using hE.trans hη.1)
    rw [show μ = finiteVectorSpectralMeasure x from rfl,
      spectralMeasureStieltjes_finiteVector_eq_stieltjesVector,
      spectralMeasureStieltjes_finiteVector_eq_stieltjesVector,← hEq] at hP
    exact (div_le_iff₀ (by norm_num : 0 < (3 : ℝ))).2
      ((hLower η hη).trans (hP.trans_eq (mul_comm _ _)))

end LevyProbe
