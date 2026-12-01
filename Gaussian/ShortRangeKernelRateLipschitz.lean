module

public import Gaussian.ShortRangeKernelContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform dependence on symmetric nonnegative jump rates via Duhamel. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators Matrix

namespace LevyProbe

/-- `universalityperturbation2`: two stochastic kernel evolutions are
Lipschitz in the supremum of the entrywise rate difference. The bound
holds uniformly on the ordered time triangle, including zero elapsed time. -/
theorem ShortRangeKernelOn.abs_entry_sub_le_of_rate_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ℝ → ι → ι → ℝ} {a b : ℝ} {U V : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn A a b U) (hV : ShortRangeKernelOn B a b V)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc a b))
    (hB : ∀ i j, ContinuousOn (fun t => B t i j) (Icc a b))
    (hSymA : ∀ t ∈ Icc a b, ∀ i j, A t i j = A t j i)
    (hSymB : ∀ t ∈ Icc a b, ∀ i j, B t i j = B t j i)
    (hRateA : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ A t i j)
    (hRateB : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ B t i j)
    {δ s t : ℝ} (hδ : 0 ≤ δ) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hDiff : ∀ u ∈ Icc s t, ∀ i j, |A u i j - B u i j| ≤ δ) (i j : ι) :
    |U s t i j - V s t i j| ≤ (t-s) * ((Fintype.card ι : ℝ) * δ) := by
  let D (u : ℝ) (i j : ι) := B u i j - A u i j
  have hEq : (fun u i j => A u i j + D u i j) = B := by
    funext u i j
    dsimp only [D]
    ring
  have hFull : ShortRangeKernelOn (fun u i j => A u i j + D u i j) a b V := hEq.symm ▸ hV
  have hSym : ∀ u ∈ Icc a b, ∀ i j, A u i j + D u i j = A u j i + D u j i := by
    intro u hu i j
    change (fun v k l => A v k l + D v k l) u i j = (fun v k l => A v k l + D v k l) u j i
    rw [hEq]
    exact hSymB u hu i j
  have hD (i j : ι) : ContinuousOn (fun u => D u i j) (Icc a b) := (hB i j).sub (hA i j)
  have hDuh := hU.duhamel_truncation hFull hA hD hSym hs ht i j
  let f (u : ℝ) := (V u t).mulVec (shortRangeGenerator (D u) (fun k => U s u k j)) i
  change V s t i j = U s t i j + ∫ u in s..t, f u at hDuh
  have hPoint (u : ℝ) (hu : u ∈ Icc s t) : |f u| ≤ (Fintype.card ι : ℝ) * δ := by
    have hUs : u ∈ Icc s b := ⟨hu.1, hu.2.trans ht.2⟩
    have hIn : u ∈ Icc a b := Icc_subset_Icc_left hs.1 hUs
    apply hV.abs_mulVec_le hSymB hRateB hIn ⟨hu.2, ht.2⟩ (i := i)
    intro k
    have hPos (l : ι) := hU.nonneg hSymA hRateA hs hUs l j
    have hMax (l : ι) : U s u l j ≤ 1 := by
      have h := (hU.absSumBound hSymA hRateA hs hUs).entry l j
      simpa only [abs_of_nonneg (hPos l)] using h
    unfold shortRangeGenerator
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _l : ι, δ := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul]
        have hDiff' : |D u k l| ≤ δ := by rw [show D u k l = B u k l - A u k l from rfl, abs_sub_comm]; exact hDiff u hu k l
        have hV' : |U s u l j - U s u k j| ≤ 1 := abs_le.mpr
          ⟨by linarith only [hPos l, hMax k], by linarith only [hPos k, hMax l]⟩
        simpa only [mul_one] using mul_le_mul hDiff' hV' (abs_nonneg _) hδ
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := s) (b := t) (C := (Fintype.card ι : ℝ) * δ) fun u hu => by
      rw [Real.norm_eq_abs]
      exact hPoint u (Ioc_subset_Icc_self (by rwa [uIoc_of_le ht.1] at hu))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1), mul_comm] at hNorm
  rwa [hDuh, show U s t i j - (U s t i j + ∫ u in s..t, f u) = -(∫ u in s..t, f u) by ring, abs_neg]

end LevyProbe
