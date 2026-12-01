module

public import Gaussian.ShortRangeFiniteSpeedTail

/-! The weighted-energy tail dominates any probability power at a polynomial entry threshold. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

/-- A bounded drift and initial exponent and a power-sized distant exponent give arbitrary
polynomial control, even when testing the kernel entry at an arbitrarily small power threshold. -/
theorem eventually_shortRange_cutoff_tail_le {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (C D₁ D₂ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ A B p : ℝ, A+B ≤ C → c*(n:ℝ)^ε ≤ p →
      Real.exp A*Real.exp B/(Real.exp p*((n:ℝ)^(-D₂))^2) ≤ (n:ℝ)^(-D₁) := by
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop hε).comp hCast).eventually_ge_atTop (C/(c/2))
  have hTail := eventually_shortRange_exp_neg_rpow_le_nat_rpow (show 0 < c/2 by positivity) hε (D₁+2*D₂)
  filter_upwards [eventually_ge_atTop (1:ℕ),hGrow,hTail] with n hn hBig hSmall A B p hC hp
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hBudget : C ≤ (c/2)*(n:ℝ)^ε := by
    have h : C ≤ (n:ℝ)^ε*(c/2) := (div_le_iff₀ (show 0 < c/2 by positivity)).mp hBig
    simpa only [mul_comm ((n:ℝ)^ε) (c/2)] using h
  rw [Real.rpow_def_of_pos hn' (-(D₁+2*D₂)),Real.exp_le_exp] at hSmall
  have hDen : Real.exp p*((n:ℝ)^(-D₂))^2 =
      Real.exp (p-2*D₂*Real.log (n:ℝ)) := by
    rw [Real.rpow_def_of_pos hn' (-D₂),sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [hDen,← Real.exp_add,← Real.exp_sub,Real.rpow_def_of_pos hn' (-D₁),Real.exp_le_exp]
  linarith only [hBudget,hSmall,hC,hp]

end LevyProbe
