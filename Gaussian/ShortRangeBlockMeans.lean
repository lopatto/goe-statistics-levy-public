module

public import Gaussian.ShortRangeNash
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiscale block means for the discrete half-Sobolev estimate. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: the arithmetic mean of a particle block. -/
def shortRangeBlockMean (S : Finset ι) (f : ι → ℝ) : ℝ := (∑ i ∈ S, f i) / (S.card : ℝ)

private theorem sq_sum_le_card_mul_sum_sq {κ : Type*} (S : Finset κ) (u : κ → ℝ) :
    (∑ i ∈ S, u i)^2 ≤ (S.card : ℝ) * (∑ i ∈ S, (u i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) u
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-- `universalityperturbation2`: one step of the block mean comparison
in LSY v4 (D.1)–(D.3). The rate bound compares the number of pairs with
the size of the inverse-square denominator. -/
theorem sq_shortRangeBlockMean_sub_le (rate : ι → ι → ℝ) (f : ι → ℝ)
    (A B : Finset ι) (hA : A.Nonempty) (hB : B.Nonempty) {C : ℝ} (hC : 0 ≤ C)
    (hRate : ∀ i j, 0 ≤ rate i j)
    (hEdge : ∀ i ∈ A, ∀ j ∈ B, i ≠ j → 1 ≤ C * ((A.card : ℝ) * (B.card : ℝ)) * rate i j) :
    (shortRangeBlockMean A f - shortRangeBlockMean B f)^2 ≤ C * shortRangeDirichletEnergy rate f := by
  let a : ℝ := A.card
  let b : ℝ := B.card
  let d (p : ι × ι) := f p.1 - f p.2
  have ha : 0 < a := by
    dsimp only [a]
    exact_mod_cast hA.card_pos
  have hb : 0 < b := by
    dsimp only [b]
    exact_mod_cast hB.card_pos
  have hP : 0 < a * b := mul_pos ha hb
  have hMean : (∑ p ∈ A ×ˢ B, d p) =
      a * b * (shortRangeBlockMean A f - shortRangeBlockMean B f) := by
    rw [Finset.sum_product]
    simp only [d, shortRangeBlockMean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    simp only [a, b]
    field_simp [ha.ne', hb.ne']
  have hSum := sq_sum_le_card_mul_sum_sq (A ×ˢ B) d
  rw [hMean, Finset.card_product, Nat.cast_mul, mul_pow] at hSum
  change (a * b)^2 * (shortRangeBlockMean A f - shortRangeBlockMean B f)^2 ≤
    (a * b) * (∑ p ∈ A ×ˢ B, (d p)^2) at hSum
  have hEnergy : (∑ p ∈ A ×ˢ B, (d p)^2) ≤ C * (a * b) * shortRangeDirichletEnergy rate f := by
    have hTerm (i j : ι) (hi : i ∈ A) (hj : j ∈ B) :
        (f i - f j)^2 ≤ C * (a * b) * (rate i j * (f j - f i)^2) := by
      by_cases hij : i = j
      · simp [hij]
      · rw [sub_sq_comm (f i) (f j), ← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) (hEdge i hi j hj hij)
    rw [Finset.sum_product]
    calc
      _ ≤ ∑ i ∈ A, ∑ j ∈ B, C * (a * b) * (rate i j * (f j - f i)^2) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hTerm i j hi hj
      _ ≤ ∑ i, ∑ j, C * (a * b) * (rate i j * (f j - f i)^2) := by
        have hNonneg (i j : ι) : 0 ≤ C * (a * b) * (rate i j * (f j - f i)^2) :=
          mul_nonneg (mul_nonneg hC hP.le) (mul_nonneg (hRate i j) (sq_nonneg _))
        calc
          _ ≤ ∑ i ∈ A, ∑ j, C * (a * b) * (rate i j * (f j - f i)^2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) (fun j _ _ => hNonneg i j)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => Finset.sum_nonneg fun j _ => hNonneg i j)
      _ = _ := by simp only [shortRangeDirichletEnergy, Finset.mul_sum]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hP)
  exact hSum.trans ((mul_le_mul_of_nonneg_left hEnergy hP.le).trans_eq (by ring))

/-- `universalityperturbation2`: a chain of block means from a singleton
to a bulk window costs the square of the number of scales in the
pointwise half-Sobolev inequality (LSY v4 Appendix D). -/
theorem sq_sub_shortRangeBlockMean_le_of_chain [DecidableEq ι]
    (rate : ι → ι → ℝ) (f : ι → ℝ) (center : ι) (blocks : ℕ → Finset ι) (steps : ℕ)
    (hStart : blocks 0 = {center}) {C : ℝ} (hC : 0 ≤ C) (hRate : ∀ i j, 0 ≤ rate i j)
    (hNonempty : ∀ j, (blocks j).Nonempty)
    (hEdge : ∀ m < steps, ∀ i ∈ blocks m, ∀ j ∈ blocks (m + 1), i ≠ j →
      1 ≤ C * (((blocks m).card : ℝ) * ((blocks (m + 1)).card : ℝ)) * rate i j) :
    (f center - shortRangeBlockMean (blocks steps) f)^2 ≤
      (steps : ℝ)^2 * C * shortRangeDirichletEnergy rate f := by
  let μ (j : ℕ) := shortRangeBlockMean (blocks j) f
  have hZero : μ 0 = f center := by simp [μ, hStart, shortRangeBlockMean]
  have hTele : (∑ j ∈ Finset.range steps, (μ j - μ (j + 1))) = μ 0 - μ steps :=
    Finset.sum_range_sub' μ steps
  have hCauchy := sq_sum_le_card_mul_sum_sq (Finset.range steps) (fun j => μ j - μ (j + 1))
  rw [hTele, hZero, Finset.card_range] at hCauchy
  refine hCauchy.trans ?_
  calc
    _ ≤ (steps : ℝ) * ∑ _j ∈ Finset.range steps, C * shortRangeDirichletEnergy rate f :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
        sq_shortRangeBlockMean_sub_le rate f (blocks j) (blocks (j + 1))
          (hNonempty j) (hNonempty (j + 1)) hC hRate (hEdge j (Finset.mem_range.mp hj))) (Nat.cast_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end LevyProbe
