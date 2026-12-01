module

public import Gaussian.ShortRangeRepulsionEnergy
public import Gaussian.ShortRangeWeightedEnergy

/-! Drift estimate for the weighted Itô energy in LSY v4, §4.1, with ordered edge sums. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: the complete finite-speed energy drift is bounded by the
energy times an explicit coefficient and retains half the dissipation. Here `c` selects
local repulsion edges, `r` is the remaining drift after recentering, `ψ'` and `ψ''` are
the cutoff derivatives, and the noise variance per unit time is `2 / N`. -/
theorem shortRange_weightedItoDrift_le (rate c : ι → ι → ℝ)
    (x w f ψ' ψ'' r : ι → ℝ) {A C N ν L K H : ℝ}
    (hN : 0 < N) (hν : 0 ≤ ν) (hL : 0 ≤ L)
    (hRateSym : ∀ i j, rate i j = rate j i) (hRate : ∀ i j, 0 ≤ rate i j)
    (hcSym : ∀ i j, c j i = c i j) (hc : ∀ i j, 0 ≤ c i j)
    (hRow : ∀ i, ∑ j, c i j ≤ C)
    (hLocal : ∀ i j, c i j / (N * (x i - x j)^2) ≤ rate i j)
    (hw : ∀ i, 0 < w i)
    (hWeightRow : ∀ i, ∑ j, rate i j * (w j - w i)^2 / (w i * w j) ≤ A)
    (hψ' : ∀ i, |ψ' i| ≤ 1)
    (hψ'Lip : ∀ i j, c i j ≠ 0 → |ψ' i - ψ' j| ≤ L * |x i - x j|)
    (hψ'' : ∀ i, |ψ'' i| ≤ K) (hRest : ∀ i, |ψ' i * r i| ≤ H) :
    let v (i : ι) := w i * f i
    let D := ∑ i, ∑ j, rate i j * (v i - v j)^2
    (∑ i, 2 * (w i)^2 * f i * shortRangeGenerator rate f i) +
      ν * (∑ i, ∑ j, c i j / (N * (x i - x j)) * v i ^ 2 * ψ' i) +
      ν * (∑ i, v i ^ 2 * (ψ' i * r i)) +
      (1 / N) * (∑ i, v i ^ 2 * (ν ^ 2 * (ψ' i)^2 + ν * ψ'' i)) ≤
      -D / 2 + (A + (ν ^ 2 / 2 + ν * L / 2) * (C / N) + ν * H +
        (ν ^ 2 + ν * K) / N) * ∑ i, v i ^ 2 := by
  intro v D
  have hD (i j : ι) : (w j * f j - w i * f i)^2 = (v i - v j)^2 := by
    dsimp [v]
    ring
  have hWeight := (le_abs_self _).trans
    (abs_shortRangeWeightError_le rate w f A hRateSym hRate hw hWeightRow)
  have hRep := (le_abs_self _).trans
    (abs_shortRange_reciprocalWeight_le c x v ψ' hN hν hL (by norm_num : (0 : ℝ) < 1 / 2)
      hcSym hc hRow hψ' hψ'Lip)
  have hRepD : (∑ i, ∑ j, c i j / (N * (x i - x j)^2) * (v i - v j)^2) ≤ D :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hLocal i j) (sq_nonneg _)
  have hRestSum : (∑ i, v i ^ 2 * (ψ' i * r i)) ≤ H * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hRest i)) (sq_nonneg _)
  have hCurvature : (∑ i, v i ^ 2 * (ν ^ 2 * (ψ' i)^2 + ν * ψ'' i)) ≤
      (ν ^ 2 + ν * K) * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm (ν ^ 2 + ν * K)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hψSq : (ψ' i)^2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg (ψ' i)) (hψ' i) 2
    simpa only [mul_one] using add_le_add
      (mul_le_mul_of_nonneg_left hψSq (sq_nonneg ν))
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hψ'' i)) hν)
  rw [shortRange_weightedDissipation_eq rate hRateSym w f]
  simp only [hD]
  change -D + _ + _ + _ + _ ≤ _
  calc
    _ ≤ -D + A * (∑ i, v i ^ 2) +
        ((1 / 2) * (∑ i, ∑ j, c i j / (N * (x i - x j)^2) * (v i - v j)^2) +
          (ν ^ 2 / (4 * (1 / 2)) + ν * L / 2) * (C / N) * ∑ i, v i ^ 2) +
        ν * (H * ∑ i, v i ^ 2) + (1 / N) * ((ν ^ 2 + ν * K) * ∑ i, v i ^ 2) :=
      add_le_add (add_le_add (add_le_add (add_le_add le_rfl hWeight) hRep)
        (mul_le_mul_of_nonneg_left hRestSum hν))
        (mul_le_mul_of_nonneg_left hCurvature (by positivity))
    _ ≤ -D + A * (∑ i, v i ^ 2) +
        ((1 / 2) * D + (ν ^ 2 / (4 * (1 / 2)) + ν * L / 2) * (C / N) * ∑ i, v i ^ 2) +
        ν * (H * ∑ i, v i ^ 2) + (1 / N) * ((ν ^ 2 + ν * K) * ∑ i, v i ^ 2) :=
      add_le_add (add_le_add (add_le_add le_rfl
        (add_le_add (mul_le_mul_of_nonneg_left hRepD (by norm_num)) le_rfl)) le_rfl) le_rfl
    _ = _ := by ring

end LevyProbe
