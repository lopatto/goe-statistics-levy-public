module

public import Gaussian.ShortRangeForcedExistence
public import Gaussian.ShortRangeKernelStability
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Uniform perturbation estimates for finite forced flows. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace LevyProbe

theorem shortRangeGenerator_const_smul {ι : Type*} [Fintype ι]
    (rate : ι → ι → ℝ) (a : ℝ) (f : ι → ℝ) :
    shortRangeGenerator rate (a • f) = a • shortRangeGenerator rate f := by
  funext i
  change (∑ j, rate i j * (a*f j-a*f i)) = a * (∑ j, rate i j*(f j-f i))
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem shortRangeGenerator_rate_sub {ι : Type*} [Fintype ι]
    (A B : ι → ι → ℝ) (f : ι → ℝ) :
    shortRangeGenerator (fun i j => A i j - B i j) f =
      shortRangeGenerator A f-shortRangeGenerator B f := by
  funext i
  change (∑ j, (A i j-B i j)*(f j-f i)) = (∑ j, A i j*(f j-f i)) - ∑ j, B i j*(f j-f i)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem continuousOn_shortRangeGenerator {ι : Type*} [Fintype ι] {S : Set ℝ}
    {rate : ℝ → ι → ι → ℝ} {f : ℝ → ι → ℝ}
    (hR : ∀ i j, ContinuousOn (fun t => rate t i j) S) (hF : ContinuousOn f S) :
    ContinuousOn (fun t => shortRangeGenerator (rate t) (f t)) S := by
  apply continuousOn_pi.2
  intro i
  unfold shortRangeGenerator
  exact continuousOn_finsetSum _ fun j _ => (hR i j).mul
    (((continuous_apply j).comp_continuousOn hF).sub
      ((continuous_apply i).comp_continuousOn hF))

theorem ShortRangeForcedSolutionOn.const_smul {ι : Type*} [Fintype ι]
    {rate : ℝ → ι → ι → ℝ} {force f : ℝ → ι → ℝ} {S : Set ℝ}
    (hf : ShortRangeForcedSolutionOn rate force f S) (a : ℝ) :
    ShortRangeForcedSolutionOn rate (fun t => a • force t) (fun t => a • f t) S := by
  intro t ht
  have h := (hf t ht).const_smul a
  rw [smul_add,← shortRangeGenerator_const_smul] at h
  exact h

/-- The sup distance between forced linear solutions with the same start is controlled by
time times the sup size of the force and rate perturbations evaluated along one solution. -/
theorem ShortRangeForcedSolutionOn.norm_sub_le_of_perturbation {ι : Type*}
    [Fintype ι] [DecidableEq ι] {a b : ℝ} (hab : a ≤ b)
    {A B : ℝ → ι → ι → ℝ} {F G x y : ℝ → ι → ℝ}
    (hx : ShortRangeForcedSolutionOn A F x (Icc a b))
    (hy : ShortRangeForcedSolutionOn B G y (Icc a b)) (hInit : x a = y a)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc a b))
    (hB : ∀ i j, ContinuousOn (fun t => B t i j) (Icc a b))
    (hSym : ∀ t ∈ Icc a b, ∀ i j, A t i j = A t j i)
    (hNonneg : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ A t i j)
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ t ∈ Icc a b, ‖shortRangeGenerator (fun i j => A t i j-B t i j) (y t) + (F t-G t)‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖x t-y t‖ ≤ (t-a)*C := by
  obtain ⟨U,hU⟩ := exists_shortRangeKernelOn hA
  let d (t : ℝ) := x t-y t
  let E (t : ℝ) := shortRangeGenerator (fun i j => A t i j-B t i j) (y t) + (F t-G t)
  have hE : ContinuousOn E (Icc a b) := (continuousOn_shortRangeGenerator
    (fun i j => (hA i j).sub (hB i j)) hy.continuousOn).add (hF.sub hG)
  have hD : ShortRangeForcedSolutionOn A E d (Icc a b) := by
    intro u hu
    have h := (hx u hu).sub (hy u hu)
    have hEq : shortRangeGenerator (A u) (d u)+E u =
        (shortRangeGenerator (A u) (x u)+F u)-(shortRangeGenerator (B u) (y u)+G u) := by
      unfold d E
      rw [shortRangeGenerator_sub,shortRangeGenerator_rate_sub]
      abel
    rw [hEq]
    exact h
  have hD₀ : d a = 0 := sub_eq_zero.2 hInit
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (sub_nonneg.2 ht.1) hC)).2
  intro i
  have hSub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  rw [Real.norm_eq_abs]
  exact hU.abs_le_time_mul_force hA hSym hNonneg (left_mem_Icc.2 hab) ht
    (fun u hu => (hD u (hSub hu)).mono hSub) (hE.mono hSub) hD₀
    (fun u hu j => (show |E u j| ≤ ‖E u‖ from norm_le_pi_norm (E u) j).trans (hBound u (hSub hu))) i

end LevyProbe
