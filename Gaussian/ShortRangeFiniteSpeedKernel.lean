module

public import Gaussian.ShortRangeKernel
import Mathlib.Combinatorics.Pigeonhole

/-! Extending a fixed-start finite-speed bound to a time interval by the kernel law. -/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: if a row at the intermediate time has small entries
outside a set of eligible labels, then some entry into the set is at least the inverse
matrix size. The semigroup property transfer in LSY v4 (4.34)–(4.38) costs one such size. -/
theorem ShortRangeKernelOn.entry_le_of_anchor_tails {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rate : ℝ → ι → ι → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hRate : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    {s r t : ℝ} (hs : s ∈ Icc a b) (hr : r ∈ Icc s b) (ht : t ∈ Icc r b)
    (i k : ι) (S : Set ι) {q p : ℝ} (hq : q < (Fintype.card ι : ℝ)⁻¹)
    (hOutside : ∀ j ∉ S, U s r i j ≤ q) (hInside : ∀ j ∈ S, U s t k j ≤ p) :
    U r t k i ≤ (Fintype.card ι : ℝ) * p := by
  let d : ℝ := Fintype.card ι
  have hι : Nonempty ι := ⟨i⟩
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hRow := hU.sum_row hSym hRate hs hr i
  have hSum : (∑ _ : ι, d⁻¹) ≤ ∑ j, U s r i j := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hRow]
    exact (mul_inv_cancel₀ hd.ne').le
  obtain ⟨j, _, hJ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hSum
  have hJS : j ∈ S := by
    by_contra hNot
    exact (hq.not_ge (hJ.trans (hOutside j hNot)))
  have hr' : r ∈ Icc a b := ⟨hs.1.trans hr.1, hr.2⟩
  have hNonneg (j' : ι) : 0 ≤ U r t k j' * U s r j' j :=
    mul_nonneg (hU.nonneg hSym hRate hr' ht k j') (hU.nonneg hSym hRate hs hr j' j)
  have hComp : (∑ j', U r t k j' * U s r j' j) = U s t k j := by
    exact congrFun (congrFun (hU.comp hSym hRate hs hr ht) k) j
  have hProd : U r t k i * U s r i j ≤ U s t k j := by
    rw [← hComp]
    exact Finset.single_le_sum (fun j' _ => hNonneg j') (Finset.mem_univ i)
  have hSmall : U r t k i * d⁻¹ ≤ p :=
    (mul_le_mul_of_nonneg_left hJ (hU.nonneg hSym hRate hr' ht k i)).trans
      (hProd.trans (hInside j hJS))
  rw [← div_eq_mul_inv] at hSmall
  exact (div_le_iff₀ hd).mp hSmall |>.trans_eq (mul_comm _ _)

end LevyProbe
