module

public import Gaussian.DeformedShiftT2PairedHeightBudget

/-! Exact separation of finite product profiles in the two height integrals. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval BigOperators

namespace LevyProbe

/-- The paired height functional depends only on the actual closed contour interval. -/
theorem deformedShiftT2PairedHeightBudget_congrOn {B ell q h : ℝ}
    (hEllQ : ell ≤ q) (hQh : q ≤ h) {f g : ℝ → ℝ} (hfg : EqOn f g (Icc ell h)) :
    deformedShiftT2PairedHeightBudget B ell q h f = deformedShiftT2PairedHeightBudget B ell q h g := by
  have hLo : (∫ y in ell..q, y*f y) = ∫ y in ell..q, y*g y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hEllQ] at hy
    change y*f y = y*g y
    rw [hfg (Icc_subset_Icc_right hQh hy)]
  have hHi : (∫ y in q..h, f y) = ∫ y in q..h, g y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hQh] at hy
    exact hfg (Icc_subset_Icc_left hEllQ hy)
  unfold deformedShiftT2PairedHeightBudget
  rw [hLo,hHi,hfg (show q ∈ Icc ell h from ⟨hEllQ,hQh⟩),
    hfg (show h ∈ Icc ell h from ⟨hEllQ.trans hQh,le_rfl⟩)]

/-- Multiplying the integrand by a constant multiplies the paired height cost. -/
theorem deformedShiftT2PairedHeightBudget_const_mul {B ell q h c : ℝ}
    (hEllQ : ell ≤ q) (hQh : q ≤ h) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc ell h)) :
    deformedShiftT2PairedHeightBudget B ell q h (fun y => c*f y) =
      c*deformedShiftT2PairedHeightBudget B ell q h f := by
  simpa only [zero_mul,add_zero] using
    (deformedShiftT2PairedHeightBudget_linear_continuous (B:=B) (c:=c) (d:=0) hEllQ hQh hf
      (continuousOn_const (c:=(0:ℝ))))

/-- Finite sums commute with the paired height functional. -/
theorem deformedShiftT2PairedHeightBudget_finset_sum {ι : Type*} {B ell q h : ℝ}
    (hEllQ : ell ≤ q) (hQh : q ≤ h) (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc ell h)) :
    deformedShiftT2PairedHeightBudget B ell q h (fun y => ∑ i ∈ s, f i y) =
      ∑ i ∈ s, deformedShiftT2PairedHeightBudget B ell q h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deformedShiftT2PairedHeightBudget]
  | @insert i s hi ih =>
    have hI := hf i (Finset.mem_insert_self i s)
    have hS (j : ι) (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    rw [show (fun y => ∑ j ∈ insert i s, f j y) = fun y => f i y+∑ j ∈ s, f j y from
      funext fun y => Finset.sum_insert hi,Finset.sum_insert hi]
    have h := deformedShiftT2PairedHeightBudget_linear_continuous (B:=B) (c:=1) (d:=1)
      hEllQ hQh hI (continuousOn_finsetSum _ hS)
    simpa only [one_mul,ih hS] using h

/-- A finite separable product profile has exactly the product of the
one-dimensional paired height costs, term by term. -/
theorem deformedShiftT2PairedHeightBudget_compose_separable {ι : Type*} {B ell q h : ℝ}
    (hEllQ : ell ≤ q) (hQh : q ≤ h) (s : Finset ι) (f g : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc ell h)) (hg : ∀ i ∈ s, ContinuousOn (g i) (Icc ell h)) :
    let J := deformedShiftT2PairedHeightBudget B ell q h
    J (fun a => J (fun v => ∑ i ∈ s, f i a*g i v)) = ∑ i ∈ s, J (f i)*J (g i) := by
  intro J
  have hInner (a : ℝ) : J (fun v => ∑ i ∈ s, f i a*g i v) = ∑ i ∈ s, f i a*J (g i) := by
    calc
      _ = ∑ i ∈ s, J (fun v => f i a*g i v) :=
        deformedShiftT2PairedHeightBudget_finset_sum hEllQ hQh s (fun i v => f i a*g i v)
          (fun i hi => continuousOn_const.mul (hg i hi))
      _ = _ := Finset.sum_congr rfl fun i hi => deformedShiftT2PairedHeightBudget_const_mul
        hEllQ hQh (hg i hi)
  simp only [hInner]
  calc
    _ = ∑ i ∈ s, J (fun a => f i a*J (g i)) :=
      deformedShiftT2PairedHeightBudget_finset_sum hEllQ hQh s (fun i a => f i a*J (g i))
        (fun i hi => (hf i hi).mul continuousOn_const)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      calc
        _ = J (fun a => J (g i)*f i a) := congrArg J (funext fun a => mul_comm _ _)
        _ = J (g i)*J (f i) := deformedShiftT2PairedHeightBudget_const_mul hEllQ hQh (hf i hi)
        _ = _ := mul_comm _ _

end LevyProbe
