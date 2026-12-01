module

public import Gaussian.ShortRangeDuhamel
public import Gaussian.ShortRangeNashFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! From the localized Nash energy estimate to a pointwise heat kernel bound. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {rate : ℝ → ι → ι → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}

/-- `universalityperturbation2`: conditional on the pathwise rate and finite-speed
bounds used in LSY v4 Lemma 4.3, the midpoint argument gives the pointwise
Nash bound. The two leakage hypotheses are the forward column and backward
row versions of the same off-core bound. -/
theorem ShortRangeKernelOn.le_of_truncated_nash (hU : ShortRangeKernelOn rate a b U)
    (hCont : ∀ i j, ContinuousOn (fun u => rate u i j) (Icc a b))
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ rate u i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (hst : s < t) (i j : ι)
    (core : Finset ι) (neighbors : ℕ → ι → Finset ι) {C leak : ℝ} (hC : 0 < C)
    (hLeakNonneg : 0 ≤ leak) {cutoff : ℕ} (hCutoff : 0 < cutoff)
    (hSize : ∀ m : ℕ, 1 ≤ m → m ≤ cutoff → ∀ k ∈ core, m ≤ (neighbors m k).card)
    (hEdge : ∀ u ∈ Icc s t, ∀ m : ℕ, 1 ≤ m → m ≤ cutoff →
      ∀ k ∈ core, ∀ l ∈ neighbors m k, k ≠ l → 1 ≤ C * (m : ℝ)^2 * rate u k l)
    (hColLeak : ∀ u ∈ Icc s t, (∑ k ∈ Finset.univ \ core, (U s u k j)^2) ≤ leak)
    (hRowLeak : ∀ u ∈ Icc s t, (∑ k ∈ Finset.univ \ core, (U u t i k)^2) ≤ leak) :
    U s t i j ≤ max (32 / (cutoff : ℝ)) (max (Real.sqrt (8 * leak)) (80 * C / (t - s))) := by
  let r := (s + t) / 2
  have hr₁ : s < r := by dsimp [r]; linarith
  have hr₂ : r < t := by dsimp [r]; linarith
  have hsr (u : ℝ) (hu : u ∈ Icc s r) : u ∈ Icc s t :=
    Icc_subset_Icc_right hr₂.le hu
  have hstAB (u : ℝ) (hu : u ∈ Icc s t) : u ∈ Icc a b :=
    Icc_subset_Icc hs.1 ht.2 hu
  have htAB : t ∈ Icc a b := Icc_subset_Icc_left hs.1 ht
  have hrSB : r ∈ Icc s b := ⟨hr₁.le, hr₂.le.trans ht.2⟩
  have hTr : t ∈ Icc r b := ⟨hr₂.le, ht.2⟩
  let K := max (32 / (cutoff : ℝ)) (max (Real.sqrt (8 * leak)) (80 * C / (t - s)))
  have hCol : ShortRangeSolutionOn rate (fun u k => U s u k j) (Icc s r) :=
    fun u hu => (hU.solution s hs j u (Icc_subset_Icc_right hrSB.2 hu)).mono
      (Icc_subset_Icc_right hrSB.2)
  have hColMass (u : ℝ) (hu : u ∈ Icc s r) : shortRangeL1Mass (fun k => U s u k j) ≤ 1 := by
    have huSB : u ∈ Icc s b := Icc_subset_Icc_right hrSB.2 hu
    simp only [shortRangeL1Mass]
    simp_rw [abs_of_nonneg (hU.nonneg hSym hRate hs huSB _ _)]
    rw [hU.sum_column hSym hs huSB]
  have hColBound : (∑ k, (U s r k j)^2) ≤ K := by
    have hHalf : 40 * C / (r - s) = 80 * C / (t - s) := by
      have h : r - s = (t - s) / 2 := by dsimp [r]; ring
      rw [h, div_div_eq_mul_div]
      ring
    simpa only [hHalf, K] using hCol.energy_le_of_truncated_nash hr₁
      (fun u hu => hSym u (hstAB u (hsr u hu)))
      (fun u hu => hRate u (hstAB u (hsr u hu)))
      core neighbors hC hLeakNonneg hCutoff hColMass hSize (fun u hu => hEdge u (hsr u hu))
      (fun u hu => hColLeak u (hsr u hu))
  let reverse (u : ℝ) := t - u
  have hReverse : MapsTo reverse (Icc 0 (t - r)) (Icc s t) := by
    intro u hu
    exact ⟨by dsimp [reverse]; linarith [hr₁.le, hu.2],
      by dsimp [reverse]; linarith [hu.1]⟩
  have hMaps : MapsTo reverse (Icc 0 (t - r)) (Icc a t) :=
    fun u hu => Icc_subset_Icc_left hs.1 (hReverse hu)
  let row (u : ℝ) (k : ι) := U (reverse u) t i k
  have hRow : ShortRangeSolutionOn (fun u => rate (reverse u)) row (Icc 0 (t - r)) := by
    intro u hu
    apply hasDerivWithinAt_pi.mpr
    intro k
    have hInner : HasDerivWithinAt reverse (-1) (Icc 0 (t - r)) u := by
      simpa [reverse] using
        ((hasDerivAt_const u t).fun_sub (hasDerivAt_id u)).hasDerivWithinAt (s := Icc 0 (t - r))
    simpa [Function.comp_def, row] using
      (hU.hasDerivWithinAt_start hCont hSym htAB i k (hMaps hu)).comp u hInner hMaps
  have hRowMass (u : ℝ) (hu : u ∈ Icc 0 (t - r)) : shortRangeL1Mass (row u) ≤ 1 := by
    have hu' : reverse u ∈ Icc s t := hReverse hu
    have ht' : t ∈ Icc (reverse u) b := ⟨hu'.2, ht.2⟩
    simp only [shortRangeL1Mass, row]
    simp_rw [abs_of_nonneg (hU.nonneg hSym hRate (hstAB _ hu') ht' _ _)]
    rw [hU.sum_row hSym hRate (hstAB _ hu') ht']
  have hRowBound : (∑ k, (U r t i k)^2) ≤ K := by
    have hHalf : 40 * C / (t - r) = 80 * C / (t - s) := by
      have h : t - r = (t - s) / 2 := by dsimp [r]; ring
      rw [h, div_div_eq_mul_div]
      ring
    have hEnd : reverse (t - r) = r := by dsimp [reverse]; ring
    simpa only [hHalf, hEnd, K, sub_zero, row] using
      hRow.energy_le_of_truncated_nash (sub_pos.mpr hr₂)
        (fun u hu => hSym _ (hstAB _ (hReverse hu)))
        (fun u hu => hRate _ (hstAB _ (hReverse hu)))
        core neighbors hC hLeakNonneg hCutoff hRowMass hSize (fun u hu => hEdge _ (hReverse hu))
        (fun u hu => hRowLeak _ (hReverse hu))
  have hCS : (U s t i j)^2 ≤ (∑ k, (U r t i k)^2) * (∑ k, (U s r k j)^2) := by
    rw [← hU.comp hSym hRate hs hrSB hTr, Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hColNonneg : 0 ≤ ∑ k, (U s r k j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (hU.nonneg hSym hRate hs ht i j) hK).mp
  rw [pow_two K]
  exact hCS.trans (mul_le_mul hRowBound hColBound hColNonneg hK)

end LevyProbe
