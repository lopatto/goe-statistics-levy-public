module

public import Gaussian.ShortRangeCompensatedLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! The original symmetric masked reciprocal equation has antitone compensated prefixes. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace LevyProbe

/-- After subtracting the continuous additive drivers, the sum of an initial
label segment can only decrease on the strictly ordered part of a path. -/
theorem antitoneOn_shortRange_compensated_prefix
    {ι : Type*} [Fintype ι] [LinearOrder ι] {a τ N : ℝ} (hN : 0 < N)
    (c : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j) (hSym : ∀ i j, c j i = c i j)
    (x W : ℝ → ι → ℝ)
    (hx : ∀ s ∈ Ioo a τ, StrictMono (x s))
    (hCont : ContinuousOn x (Ioo a τ))
    (hEq : ∀ s ∈ Ioo a τ, ∀ t ∈ Ioo a τ, s ≤ t → ∀ i,
      (x t i-W t i)-(x s i-W s i) = ∫ v in s..t, N⁻¹*(∑ j, c i j/(x v i-x v j)))
    (S : Finset ι) (hS : ∀ i ∈ S, ∀ j, j ≤ i → j ∈ S) :
    AntitoneOn (fun s => ∑ i ∈ S, (x s i-W s i)) (Ioo a τ) := by
  intro s hs t ht hst
  have hSub : Icc s t ⊆ Ioo a τ := fun v hv => ⟨hs.1.trans_le hv.1,hv.2.trans_lt ht.2⟩
  have hC (i : ι) : ContinuousOn (fun v => N⁻¹*(∑ j, c i j/(x v i-x v j))) (Icc s t) := by
    apply continuousOn_const.mul
    refine continuousOn_finsetSum _ fun j _ => ?_
    by_cases hij : i = j
    · subst j
      simp only [sub_self,div_zero]
      exact continuousOn_const
    · have hXi (k : ι) := (continuous_apply k).comp_continuousOn (hCont.mono hSub)
      exact continuousOn_const.div ((hXi i).sub (hXi j)) fun v hv =>
        sub_ne_zero.mpr ((hx v (hSub hv)).injective.ne hij)
  let F (i : ι) (v : ℝ) := N⁻¹*(∑ j, c i j/(x v i-x v j))
  have hFI (i : ι) : IntervalIntegrable (F i) volume s t := (hC i).intervalIntegrable_of_Icc hst
  apply sub_nonpos.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [hEq s hs t ht hst]
  change (∑ i ∈ S, ∫ v in s..t, F i v) ≤ 0
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hFI i)]
  have h := intervalIntegral.integral_nonneg (μ := volume) hst (f := fun v => -(∑ i ∈ S, F i v))
    (fun v hv => by
      apply neg_nonneg.mpr
      unfold F
      rw [← Finset.mul_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hN.le)
        (sum_shortRange_reciprocal_prefix_nonpos c hc hSym (x v) (hx v (hSub hv)).monotone S hS))
  rw [intervalIntegral.integral_neg] at h
  exact neg_nonneg.mp h

end LevyProbe
