module

public import Gaussian.ShortRangeIndexSobolev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mass errors in the local means of the short-range kernel and continuum sample. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

variable {ι κ : Type*} [Fintype κ]

/-- `universalityperturbation2`: local continuum mass is an average of its
column masses with positive input weights. The weighted absolute error
allows the starting tail to have a weaker column estimate. -/
theorem abs_shortRangeBlock_mass_sub_weights_le (block : Finset ι)
    (P : ι → κ → ℝ) (weights error : κ → ℝ) (hWeights : ∀ j, 0 ≤ weights j)
    (hColumn : ∀ j, |(∑ i ∈ block, P i j) - 1| ≤ error j) :
    |(∑ i ∈ block, ∑ j, P i j * weights j) - (∑ j, weights j)| ≤ ∑ j, weights j * error j := by
  have hPair : (∑ i ∈ block, ∑ j, P i j * weights j) - (∑ j, weights j) =
      ∑ j, weights j * ((∑ i ∈ block, P i j) - 1) := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    simp only [Finset.mul_sum, mul_sub, mul_one, mul_comm]
  rw [hPair]
  calc
    _ ≤ ∑ j, |weights j * ((∑ i ∈ block, P i j) - 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul, abs_of_nonneg (hWeights j)]
      exact mul_le_mul_of_nonneg_left (hColumn j) (hWeights j)

/-- `universalityperturbation2`: deleting labels outside an observation
window costs exactly the mass in the tail (LSY v4 (3.170)). -/
theorem abs_shortRangeBlock_mass_sub_total_eq [Fintype ι] [DecidableEq ι] (block : Finset ι) (f : ι → ℝ)
    (hF : ∀ i, 0 ≤ f i) : |(∑ i ∈ block, f i) - (∑ i, f i)| = ∑ i ∈ Finset.univ \ block, f i := by
  have hPart := Finset.sum_sdiff (s₁ := block) (s₂ := Finset.univ) (f := f) (Finset.subset_univ _)
  rw [← hPart, sub_add_eq_sub_sub]
  have hNonneg : 0 ≤ ∑ i ∈ Finset.univ \ block, f i := Finset.sum_nonneg (fun i _ => hF i)
  rw [show (∑ i ∈ block, f i) - (∑ i ∈ Finset.univ \ block, f i) - (∑ i ∈ block, f i) =
    -(∑ i ∈ Finset.univ \ block, f i) by ring, abs_neg, abs_of_nonneg hNonneg]

/-- `universalityperturbation2`: combine the half-Sobolev pointwise bound
with the mass difference on the interval (LSY v4 (3.169)). -/
theorem sq_shortRange_wf_sub_le_energy_add_mass {n : ℕ} (rate : Fin n → Fin n → ℝ)
    (w f : Fin n → ℝ) (center : Fin n) (radius : ℕ) (hLeft : radius ≤ center.val)
    (hRight : center.val + radius < n) {c error : ℝ} (hc : 0 < c) (hError : 0 ≤ error)
    (hRate : ∀ i j, 0 ≤ rate i j)
    (hLower : ∀ i ∈ shortRangeIndexBlock center radius, ∀ j ∈ shortRangeIndexBlock center radius,
      i ≠ j → c * ((Nat.dist i.val j.val : ℝ)^2)⁻¹ ≤ rate i j)
    (hMass : |(∑ i ∈ shortRangeIndexBlock center radius, w i) -
      (∑ i ∈ shortRangeIndexBlock center radius, f i)| ≤ error) :
    (w center - f center)^2 ≤ 2 * ((Nat.clog 2 (radius + 1) : ℕ) : ℝ)^2 * (4 / c) *
      shortRangeDirichletEnergy rate (w - f) + 2 * (error / (2 * (radius : ℝ) + 1))^2 := by
  let block := shortRangeIndexBlock center radius
  let v := w - f
  let mean := shortRangeBlockMean block v
  have hMean : |mean| ≤ error / (2 * (radius : ℝ) + 1) := by
    have hCard : (block.card : ℝ) = 2 * (radius : ℝ) + 1 := by
      change ((shortRangeIndexBlock center radius).card : ℝ) = _
      rw [card_shortRangeIndexBlock center radius hLeft hRight]
      push_cast
      ring
    unfold mean shortRangeBlockMean
    rw [hCard, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (radius : ℝ) + 1)]
    simp only [v, Pi.sub_apply, Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right hMass (by positivity)
  have hMeanSq : mean^2 ≤ (error / (2 * (radius : ℝ) + 1))^2 := by
    rw [← sq_abs mean]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hMean
  have h := sq_sub_shortRangeIndexBlockMean_le rate v center radius hLeft hRight hc hRate hLower
  have hSum : (v center)^2 ≤ 2 * (v center - mean)^2 + 2 * mean^2 := by
    nlinarith only [sq_nonneg (v center - 2 * mean)]
  change (v center)^2 ≤ _
  exact hSum.trans (by
    have h' := add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hMeanSq (by norm_num : (0 : ℝ) ≤ 2))
    exact h'.trans_eq (by ring))

end LevyProbe
