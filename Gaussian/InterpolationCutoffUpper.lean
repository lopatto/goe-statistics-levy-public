module

public import Gaussian.InterpolationSymmetricCutoff

/-! The exact maximal cutoff fits the open differentiable quantile chart. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The right deformed cumulative test bounds the number of admissible ranks. -/
theorem symmetricBulkCutoffAdmissible_rank_le
    {F S ρ : ℝ → ℝ} {N p center r C : ℝ} {k : ℕ}
    (hN : 0 < N) (hr : 0 ≤ r) (hF0 : F 0 = (center+p)/N)
    (hD : ∀ E ∈ Icc 0 r, HasDerivAt F (ρ E) E ∧ ρ E ≤ C)
    (hk : symmetricBulkCutoffAdmissible F S N p center r k) :
    (k : ℝ) ≤ N*C*r := by
  have hC : ContinuousOn F (Icc 0 r) :=
    fun E hE => (hD E hE).1.continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℝ F (interior (Icc 0 r)) :=
    fun E hE => (hD E (interior_subset hE)).1.differentiableAt.differentiableWithinAt
  have hU := (convex_Icc (0 : ℝ) r).image_sub_le_mul_sub_of_deriv_le hC hDiff
    (fun E hE => by
      rw [(hD E (interior_subset hE)).1.deriv]
      exact (hD E (interior_subset hE)).2) 0 ⟨le_rfl,hr⟩ r ⟨hr,le_rfl⟩ hr
  rw [sub_zero] at hU
  have hR := hk.2.1
  rw [show (center+(k : ℝ)+p)/N = (center+p)/N+(k : ℝ)/N by ring,← hF0] at hR
  have hK : (k : ℝ)/N ≤ C*r := by linarith only [hU,hR]
  exact ((div_le_iff₀ hN).1 hK).trans_eq (by ring)

end LevyProbe
