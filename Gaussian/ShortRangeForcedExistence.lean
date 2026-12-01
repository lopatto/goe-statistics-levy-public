module

public import Gaussian.ShortRangeDuhamel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Forced finite linear equations follow from the homogeneous evolution. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace LevyProbe

/-- The finite forced differential equation for a given continuous rate and forcing. -/
def ShortRangeForcedSolutionOn {ι : Type*} [Fintype ι]
    (rate : ℝ → ι → ι → ℝ) (force f : ℝ → ι → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt f (shortRangeGenerator (rate t) (f t) + force t) S t

theorem ShortRangeForcedSolutionOn.continuousOn {ι : Type*} [Fintype ι]
    {rate : ℝ → ι → ι → ℝ} {force f : ℝ → ι → ℝ} {S : Set ℝ}
    (hf : ShortRangeForcedSolutionOn rate force f S) : ContinuousOn f S :=
  fun t ht => (hf t ht).continuousWithinAt

/-- Add two stationary coordinates with values zero and one so that an ordinary finite linear
generator supplies the prescribed inhomogeneous force. The resulting solution exists for
every continuous finite rate and force on the compact interval. -/
theorem exists_shortRangeForcedSolutionOn {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a ≤ b)
    {rate : ℝ → ι → ι → ℝ} {force : ℝ → ι → ℝ}
    (hR : ∀ i j, ContinuousOn (fun t => rate t i j) (Icc a b))
    (hF : ContinuousOn force (Icc a b)) (v : ι → ℝ) :
    ∃ f : ℝ → ι → ℝ, f a = v ∧ ShortRangeForcedSolutionOn rate force f (Icc a b) := by
  let κ := Fin 2 ⊕ ι
  let A (t : ℝ) (i j : κ) : ℝ := match i,j with
    | .inl _, _ => 0
    | .inr i, .inl j => if j = 0 then -force t i else force t i
    | .inr i, .inr j => rate t i j
  let x (i : κ) : ℝ := match i with
    | .inl j => j.val
    | .inr i => v i
  have hA (i j : κ) : ContinuousOn (fun t => A t i j) (Icc a b) := by
    cases i with
    | inl _ => exact continuousOn_const
    | inr i =>
      cases j with
      | inr j => exact hR i j
      | inl j =>
        have hi : ContinuousOn (fun t => force t i) (Icc a b) := (continuous_apply i).comp_continuousOn hF
        by_cases e : j = 0
        · simp only [A,ite_eq_left e]
          exact hi.neg
        · simp only [A,ite_eq_right e]
          exact hi
  obtain ⟨g,hg₀,hg⟩ := exists_shortRangeSolutionOn hab hA x
  have hD (l : Fin 2) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun u => g u (Sum.inl l)) 0 (Icc a b) t := by
    have h := hasDerivWithinAt_pi.1 (hg t ht) (Sum.inl l)
    simpa only [shortRangeGenerator,A,zero_mul,Finset.sum_const_zero] using h
  have hC (l : Fin 2) (t : ℝ) (ht : t ∈ Icc a b) : g t (Sum.inl l) = l.val := by
    have hSub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hDer (u : ℝ) (hu : u ∈ Ioo a t) :
        HasDerivAt (fun u => g u (Sum.inl l)) 0 u :=
      ((hD l u (hSub (Ioo_subset_Icc_self hu))).mono hSub).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun u hu => ((hD l u (hSub hu)).mono hSub).continuousWithinAt) hDer intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h
    have hEq : g t (Sum.inl l) = g a (Sum.inl l) := sub_eq_zero.1 h.symm
    rw [hEq,hg₀]
  let f (t : ℝ) (i : ι) := g t (Sum.inr i)
  have hf₀ : f a = v := by funext i; exact congrFun hg₀ (Sum.inr i)
  refine ⟨f,hf₀,?_⟩
  intro t ht
  apply hasDerivWithinAt_pi.2
  intro i
  have h := hasDerivWithinAt_pi.1 (hg t ht) (Sum.inr i)
  have he : shortRangeGenerator (A t) (g t) (Sum.inr i) =
      (shortRangeGenerator (rate t) (f t) + force t) i := by
    unfold shortRangeGenerator
    rw [Fintype.sum_sum_type,Fin.sum_univ_two]
    have hOne : (1 : Fin 2) ≠ 0 := by decide
    simp only [A,ite_eq_left rfl,ite_eq_right hOne,Pi.add_apply,hC _ t ht,Fin.val_zero,
      Fin.val_one,Nat.cast_zero,Nat.cast_one,f]
    ring
  rwa [he] at h

end LevyProbe
