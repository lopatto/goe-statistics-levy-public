module

public import Gaussian.ShortRangeKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A comparison principle on one side of a finite short-range kernel. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem hasDerivAt_max_zero_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0)^2) (2 * max x 0) x := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := (0 : ℝ))
    (g := fun z : ℝ => 2 * max z 0) ?_ ?_ ?_ x
  · intro y hy
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · rw [max_eq_right hlt.le, mul_zero]
      apply (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hlt] with z hz
      simp [max_eq_right (le_of_lt (mem_Iio.mp hz))]
    · rw [max_eq_left hgt.le]
      have hp : HasDerivAt (fun z : ℝ => z^2) (2 * y) y := by
        convert hasDerivAt_pow 2 y using 1
        ring
      apply hp.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      rw [max_eq_left (le_of_lt (mem_Ioi.mp hz))]
  · exact ((continuous_id.max continuous_const).pow 2).continuousAt
  · exact (continuous_const.mul (continuous_id.max continuous_const)).continuousAt

/-- `universalityperturbation2`: an upper bound on the initial solution
in a region and on the endpoints of every edge entering it persists
inside the region. Very large rates across close gaps do not enter the
bound, because their contribution has a dissipative sign. -/
theorem ShortRangeSolutionOn.le_of_boundary {rate : ℝ → ι → ι → ℝ} {f : ℝ → ι → ℝ}
    {a b c : ℝ} (hab : a ≤ b) (hf : ShortRangeSolutionOn rate f (Icc a b))
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hNonneg : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j) (region : Finset ι)
    (hInitial : ∀ i ∈ region, f a i ≤ c)
    (hBoundary : ∀ t ∈ Icc a b, ∀ i ∈ region, ∀ j ∉ region, rate t i j ≠ 0 → f t j ≤ c)
    {t : ℝ} (ht : t ∈ Icc a b) (i : ι) (hi : i ∈ region) : f t i ≤ c := by
  let v (t : ℝ) (i : ι) := if i ∈ region then max (f t i - c) 0 else 0
  let Φ (t : ℝ) := ∑ i, (v t i)^2
  let Ψ (t : ℝ) := ∑ i, 2 * v t i * shortRangeGenerator (rate t) (f t) i
  have hDeriv (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt Φ (Ψ u) (Icc a b) u := by
    apply HasDerivWithinAt.fun_sum
    intro j _
    by_cases hj : j ∈ region
    · have h := (hasDerivWithinAt_pi.mp (hf u hu) j).sub_const c
      simpa [v, hj, Function.comp_def] using
        (hasDerivAt_max_zero_sq (f u j - c)).comp_hasDerivWithinAt u h
    · simpa [v, hj] using hasDerivWithinAt_const u (Icc a b) (0 : ℝ)
  have hΨ (u : ℝ) (hu : u ∈ Icc a b) : Ψ u ≤ 0 := by
    let internal (i j : ι) := if i ∈ region ∧ j ∈ region then rate u i j else 0
    let external (i j : ι) := if i ∈ region ∧ j ∉ region then rate u i j else 0
    have hInSym (i j : ι) : internal i j = internal j i := by
      by_cases hi : i ∈ region <;> by_cases hj : j ∈ region <;> simp [internal, hi, hj, hSym u hu i j]
    have hSplit (i : ι) : 2 * v u i * shortRangeGenerator (rate u) (f u) i =
        2 * v u i * shortRangeGenerator internal (f u) i +
          2 * v u i * shortRangeGenerator external (f u) i := by
      by_cases hi : i ∈ region
      · unfold shortRangeGenerator
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ region <;> simp [internal, external, hi, hj]
      · simp [v, hi]
    have hInTerm (i j : ι) : 0 ≤ internal i j * ((v u j - v u i) * (f u j - f u i)) := by
      by_cases h : i ∈ region ∧ j ∈ region
      · have hM : Monotone (fun x : ℝ => max (x-c) 0) := fun _ _ h => max_le_max (sub_le_sub_right h _) le_rfl
        have hTerm : 0 ≤ (v u j - v u i) * (f u j - f u i) := by
          simp [v, h.1, h.2]
          rcases le_total (f u i) (f u j) with h' | h'
          · exact mul_nonneg (sub_nonneg.mpr (hM h')) (sub_nonneg.mpr h')
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hM h')) (sub_nonpos.mpr h')
        exact mul_nonneg (by simpa [internal, h] using hNonneg u hu i j) hTerm
      · simp [internal, h]
    have hIn : (∑ j, 2 * v u j * shortRangeGenerator internal (f u) j) ≤ 0 := by
      simp only [mul_assoc, ← Finset.mul_sum, sum_mul_shortRangeGenerator_eq internal hInSym]
      have hSum := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
        Finset.sum_nonneg (s := Finset.univ) fun j _ => hInTerm i j
      nlinarith only [hSum]
    have hOut : (∑ j, 2 * v u j * shortRangeGenerator external (f u) j) ≤ 0 := by
      simp only [shortRangeGenerator, Finset.mul_sum]
      refine Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun k _ => ?_
      by_cases hSite : j ∈ region ∧ k ∉ region
      · by_cases hR : rate u j k = 0
        · simp [external, hSite, hR]
        by_cases hV : f u j ≤ c
        · simp [v, hSite.1, max_eq_right (sub_nonpos.mpr hV)]
        have hGap : f u k - f u j ≤ 0 := sub_nonpos.mpr
          ((hBoundary u hu j hSite.1 k hSite.2 hR).trans (le_of_not_ge hV))
        have hRate : 0 ≤ external j k := by simpa [external, hSite] using hNonneg u hu j k
        have hV' : 0 ≤ v u j := by simp [v, hSite.1]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hRate hGap)
      · simp [external, hSite]
    unfold Ψ
    simp only [hSplit, Finset.sum_add_distrib]
    linarith only [hIn, hOut]
  have hAnti : AntitoneOn Φ (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (fun u hu => (hDeriv u hu).continuousWithinAt)
      (fun u hu => (hDeriv u (interior_subset hu)).mono interior_subset)
      (fun u hu => hΨ u (interior_subset hu))
  have hZero : Φ a = 0 := by
    unfold Φ
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ region
    · simp [v, hj, max_eq_right (sub_nonpos.mpr (hInitial j hj))]
    · simp [v, hj]
  have hΦ := hAnti ⟨le_rfl, hab⟩ ht ht.1
  rw [hZero] at hΦ
  have hSquare : (v t i)^2 ≤ Φ t := Finset.single_le_sum (f := fun j => (v t j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hv : v t i = 0 := by nlinarith only [hSquare.trans hΦ]
  rw [show v t i = max (f t i - c) 0 by simp [v, hi]] at hv
  exact sub_nonpos.mp (hv ▸ le_max_left (f t i - c) 0)

/-- `universalityperturbation2`: a kernel column bounded on the buffer
around a side of the system is bounded on that entire side. This
extends bulk finite speed to pairs of exterior endpoints. -/
theorem ShortRangeKernelOn.entry_le_of_boundary {rate : ℝ → ι → ι → ℝ} {a b : ℝ}
    {U : ℝ → ℝ → Matrix ι ι ℝ} (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hNonneg : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (region : Finset ι) {i j : ι}
    (hi : i ∈ region) (hj : j ∉ region) {c : ℝ} (hc : 0 ≤ c)
    (hBoundary : ∀ t ∈ Icc s b, ∀ i ∈ region, ∀ k ∉ region, rate t i k ≠ 0 → U s t k j ≤ c) :
    U s t i j ≤ c := by
  refine (hU.solution s hs j).le_of_boundary hs.2
    (fun u hu => hSym u (Icc_subset_Icc_left hs.1 hu))
    (fun u hu => hNonneg u (Icc_subset_Icc_left hs.1 hu)) region ?_ hBoundary ht i hi
  intro k hk
  have hkne : k ≠ j := fun h => hj (h ▸ hk)
  change U s s k j ≤ c
  simpa [hU.initial s hs, Matrix.one_apply, hkne] using hc

end LevyProbe
