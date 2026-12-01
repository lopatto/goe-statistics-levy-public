module

public import Gaussian.ShortRangeDuhamel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Localized Duhamel forcing for the interpolated particle derivative. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `universalityperturbation2`: if the external forcing is zero on the
core, only the mass of the transition from its complement matters. -/
theorem abs_mulVec_le_of_supported_force (A : Matrix ι ι ℝ) (i : ι)
    (core : Finset ι) (force : ι → ℝ) {leakage bound : ℝ} (hBound : 0 ≤ bound)
    (hMass : (∑ j ∈ Finset.univ \ core, |A i j|) ≤ leakage)
    (hZero : ∀ j ∈ core, force j = 0) (hForce : ∀ j ∉ core, |force j| ≤ bound) :
    |A.mulVec force i| ≤ leakage * bound := by
  unfold Matrix.mulVec dotProduct
  have hEq : (∑ j ∈ Finset.univ \ core, A i j * force j) = ∑ j, A i j * force j := by
    apply Finset.sum_subset (Finset.sdiff_subset)
    intro j _ hj
    have hj' : j ∈ core := by simpa [Finset.mem_sdiff] using hj
    rw [hZero j hj', mul_zero]
  rw [← hEq]
  calc
    _ ≤ ∑ j ∈ Finset.univ \ core, |A i j * force j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.univ \ core, |A i j| * bound := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hForce j (Finset.mem_sdiff.mp hj).2) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hMass hBound

/-- `universalityperturbation2`: the nonlocalized part of the source in
LSY v4 (3.63) is propagated only by the small transition mass from the
complement of the core. -/
theorem ShortRangeKernelOn.abs_sub_evolution_le_of_forcing_tail {rate : ℝ → ι → ι → ℝ} {a b : ℝ}
    {U : ℝ → ℝ → Matrix ι ι ℝ} (hU : ShortRangeKernelOn rate a b U)
    (hCont : ∀ i j, ContinuousOn (fun u => rate u i j) (Icc a b))
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    {g force : ℝ → ι → ℝ}
    (hg : ∀ u ∈ Icc s t, HasDerivWithinAt g
      (shortRangeGenerator (rate u) (g u) + force u) (Icc s t) u)
    (hForceCont : ContinuousOn force (Icc s t)) (i : ι) (core : Finset ι)
    {leakage bound : ℝ} (hBound : 0 ≤ bound)
    (hMass : ∀ u ∈ Icc s t, (∑ j ∈ Finset.univ \ core, |U u t i j|) ≤ leakage)
    (hZero : ∀ u ∈ Icc s t, ∀ j ∈ core, force u j = 0)
    (hForce : ∀ u ∈ Icc s t, ∀ j ∉ core, |force u j| ≤ bound) :
    |g t i - (U s t).mulVec (g s) i| ≤ (t-s) * (leakage * bound) := by
  rw [hU.duhamel hCont hSym hs ht hg hForceCont i, add_sub_cancel_left]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => (U u t).mulVec (force u) i) (a := s) (b := t) (C := leakage * bound) fun u hu => by
      have hu' := Ioc_subset_Icc_self (by rwa [uIoc_of_le ht.1] at hu)
      rw [Real.norm_eq_abs]
      exact abs_mulVec_le_of_supported_force (U u t) i core (force u) hBound (hMass u hu')
        (hZero u hu') (hForce u hu')
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1), mul_comm (leakage * bound)] using h

/-- `universalityperturbation2`: converting the kernel estimate to a
weighted row sum retains the entry error on the comparison window and
the separate row masses outside it. -/
theorem abs_sub_mulVec_le_of_local_entry_bound (A B : Matrix ι ι ℝ) (i : ι)
    (core : Finset ι) (v : ι → ℝ) {error tailA tailB bound : ℝ} (hBound : 0 ≤ bound)
    (hCore : ∀ j ∈ core, |A i j - B i j| ≤ error)
    (hTailA : (∑ j ∈ Finset.univ \ core, |A i j|) ≤ tailA)
    (hTailB : (∑ j ∈ Finset.univ \ core, |B i j|) ≤ tailB)
    (hV : ∀ j, |v j| ≤ bound) :
    |A.mulVec v i - B.mulVec v i| ≤ ((core.card : ℝ) * error + tailA + tailB) * bound := by
  unfold Matrix.mulVec dotProduct
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  have hCoreSum : (∑ j ∈ core, |A i j - B i j|) ≤ (core.card : ℝ) * error := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum hCore)
  have hFarSum : (∑ j ∈ Finset.univ \ core, |A i j - B i j|) ≤ tailA + tailB := by
    have h := Finset.sum_le_sum (s := Finset.univ \ core) (fun j _ => abs_sub (A i j) (B i j))
    rw [Finset.sum_add_distrib] at h
    exact h.trans (add_le_add hTailA hTailB)
  have hSum : (∑ j, |A i j - B i j|) ≤ (core.card : ℝ) * error + tailA + tailB := by
    rw [← Finset.sum_sdiff (Finset.subset_univ core)]
    exact (add_le_add hFarSum hCoreSum).trans_eq (by ring)
  calc
    _ ≤ ∑ j, |(A i j - B i j) * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j - B i j| * bound := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hV j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hSum hBound

end LevyProbe
