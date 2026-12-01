module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A fixed lower-anchor height fits the genuinely native GOE rank band. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The intermediate lower-column height and its spatial pole factor
are independent of the matrix dimension and the original bulk radius. -/
theorem exists_eventually_dysonPaddedMixed_anchorScale
    {δ U c : ℝ} (hδ : 0 < δ) (hU : 0 ≤ U) (hc : 0 < c) :
    ∃ D η₀ : ℝ, 1 ≤ D ∧ 0 < η₀ ∧ η₀ ≤ 1/4 ∧ 2*U/D ≤ c/2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ (i : Fin (n+1)), i.val = n/2 →
        ((n+1:ℕ):ℝ)^(-δ) ≤ η₀ ∧ n/4 ≤ i.val ∧ i.val+n/4 ≤ n ∧
        2*(D*η₀)*U*((2*n+1:ℕ):ℝ) ≤ ((n/4:ℕ):ℝ) := by
  let D := max 1 (4*U/c)
  let η₀ := min (1/4 : ℝ) (1/(24*D*(U+1)))
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hη₀ : 0 < η₀ := lt_min (by norm_num) (by positivity)
  have hTail : 2*U/D ≤ c/2 := by
    rw [div_le_div_iff₀ hD₀ (by norm_num : (0:ℝ) < 2)]
    exact ((by ring : 2*U*2 = 4*U).le.trans ((div_le_iff₀ hc).1 (le_max_right _ _))).trans_eq (mul_comm _ _)
  have hFix : 2*(D*η₀)*U ≤ 1/12 := by
    have hη : η₀ ≤ 1/(24*D*(U+1)) := min_le_right _ _
    have hQ := (le_div_iff₀ (show 0 < 24*D*(U+1) by positivity)).1 hη
    have hB : (2*(D*η₀)*U)*12 ≤ 1 := by
      nlinarith only [hQ,mul_nonneg hD₀.le hη₀.le]
    exact (le_div_iff₀ (by norm_num : 0 < (12:ℝ))).2 hB
  have hCast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hHeight := ((tendsto_rpow_neg_atTop hδ).comp hCast).eventually_le_const hη₀
  refine ⟨D,η₀,hD,hη₀,min_le_left _ _,hTail,?_⟩
  filter_upwards [eventually_ge_atTop (10 : ℕ),hHeight] with n hn hHeight
  intro i hi
  have hRank : (2*n+1:ℕ) ≤ 12*(n/4) := by omega
  have hR : ((2*n+1:ℕ):ℝ) ≤ 12*((n/4:ℕ):ℝ) := by exact_mod_cast hRank
  refine ⟨hHeight,by omega,by omega,?_⟩
  refine (mul_le_mul_of_nonneg_right hFix (Nat.cast_nonneg _)).trans ?_
  linarith only [hR]

end LevyProbe
