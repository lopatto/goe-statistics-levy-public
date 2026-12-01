module

public import Gaussian.AdditiveDriftWindow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.ContinuousMap.Compact

/-! Stability and uniqueness for arbitrary continuous additive signals. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval NNReal

namespace LevyProbe

private theorem AdditiveDriftWindowSolves.hasDerivWithinAt_centered {n : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {R : (Fin n → ℝ) → Fin n → ℝ} (hR : Continuous R)
    {z : Fin n → ℝ} {C X : DysonWindowPath n T} (hX : AdditiveDriftWindowSolves hT R z C X)
    {u : ℝ} (hu : u ∈ Icc 0 T) :
    HasDerivWithinAt (fun v => extendDysonWindowPath hT X v -
      (extendDysonWindowPath hT C v-C ⟨0,left_mem_Icc.2 hT⟩))
      (R (extendDysonWindowPath hT X u)) (Icc 0 T) u := by
  let F (v : ℝ) := R (extendDysonWindowPath hT X v)
  have hF : Continuous F := hR.comp (continuous_extendDysonWindowPath hT X)
  have hDeriv := (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 u)
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).const_add z
  apply hDeriv.hasDerivWithinAt.congr_of_mem _ hu
  intro v hv
  have hEq := hX ⟨v,hv⟩
  rw [extendDysonWindowPath_of_mem _ _ hv,extendDysonWindowPath_of_mem _ _ hv,hEq]
  unfold F
  abel

/-- The solution is stable in its initial value and in the sup norm of the unnormalized signal.
The factor two accounts for subtracting the signal at the starting time. -/
theorem AdditiveDriftWindowSolves.norm_sub_le {n : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {R : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0} (hR : LipschitzWith K R)
    {x y : Fin n → ℝ} {C D X Y : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves hT R x C X) (hY : AdditiveDriftWindowSolves hT R y D Y) :
    ‖X-Y‖ ≤ (‖x-y‖+2*‖C-D‖)*Real.exp ((K:ℝ)*T) := by
  let t₀ : Icc (0:ℝ) T := ⟨0,left_mem_Icc.2 hT⟩
  let X' := extendDysonWindowPath hT X
  let Y' := extendDysonWindowPath hT Y
  let S (u : ℝ) := extendDysonWindowPath hT C u-C t₀
  let V (u : ℝ) := extendDysonWindowPath hT D u-D t₀
  let A (u : ℝ) := (X' u-S u)-(Y' u-V u)
  let δ := ‖x-y‖
  let η := ‖C-D‖
  let E (u : ℝ) := R (X' u)-R (Y' u)
  have hA : Continuous A :=
    (((continuous_extendDysonWindowPath hT X).sub
      ((continuous_extendDysonWindowPath hT C).sub continuous_const))).sub
      ((continuous_extendDysonWindowPath hT Y).sub
        ((continuous_extendDysonWindowPath hT D).sub continuous_const))
  have hD (u : ℝ) (hu : u ∈ Ico 0 T) : HasDerivWithinAt A (E u) (Ici u) u := by
    have hu' := Ico_subset_Icc_self hu
    exact ((hX.hasDerivWithinAt_centered hR.continuous hu').sub
      (hY.hasDerivWithinAt_centered hR.continuous hu')).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
  have hAbase : ‖A 0‖ ≤ δ := by
    have hZ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
    unfold A S V X' Y'
    rw [extendDysonWindowPath_of_mem hT X hZ,extendDysonWindowPath_of_mem hT Y hZ,
      extendDysonWindowPath_of_mem hT C hZ,extendDysonWindowPath_of_mem hT D hZ]
    change ‖(X t₀-(C t₀-C t₀))-(Y t₀-(D t₀-D t₀))‖ ≤ δ
    rw [hX.initial,hY.initial,sub_self,sub_self,sub_zero,sub_zero]
  have hSV (u : ℝ) : ‖S u-V u‖ ≤ 2*η := by
    have hTerm (t : Icc (0:ℝ) T) : ‖C t-D t‖ ≤ η :=
      ContinuousMap.norm_coe_le_norm (C-D) t
    unfold S V
    rw [show extendDysonWindowPath hT C u-C t₀ -
        (extendDysonWindowPath hT D u-D t₀) =
        (C (projIcc 0 T hT u)-D (projIcc 0 T hT u))-(C t₀-D t₀) by
      unfold extendDysonWindowPath
      abel]
    calc
      _ ≤ ‖C (projIcc 0 T hT u)-D (projIcc 0 T hT u)‖+‖C t₀-D t₀‖ := _root_.norm_sub_le _ _
      _ ≤ η+η := add_le_add (hTerm _) (hTerm _)
      _ = _ := by ring
  have hXY (u : ℝ) : X' u-Y' u = A u+(S u-V u) := by unfold A; abel
  have hB (u : ℝ) (_ : u ∈ Ico 0 T) : ‖E u‖ ≤ (K:ℝ)*‖A u‖+2*(K:ℝ)*η := by
    calc
      ‖E u‖ ≤ (K:ℝ)*‖X' u-Y' u‖ := by
        simpa only [E,dist_eq_norm] using hR.dist_le_mul (X' u) (Y' u)
      _ ≤ (K:ℝ)*(‖A u‖+2*η) := by
        rw [hXY]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl (hSV u))) K.coe_nonneg
      _ = _ := by ring
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hA.continuousOn hD hAbase hB
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖X t-Y t‖ ≤ (δ+2*η)*Real.exp ((K:ℝ)*T)
  have hValue : X' t.val-Y' t.val = X t-Y t := by
    change extendDysonWindowPath hT X t.val-extendDysonWindowPath hT Y t.val = _
    rw [extendDysonWindowPath_of_mem hT X t.property,extendDysonWindowPath_of_mem hT Y t.property]
  rw [← hValue,hXY]
  calc
    _ ≤ ‖A t.val‖+‖S t.val-V t.val‖ := norm_add_le _ _
    _ ≤ gronwallBound δ K (2*(K:ℝ)*η) T+2*η := by
      apply add_le_add _ (hSV t.val)
      have hu := hG t.val t.property
      rw [sub_zero] at hu
      exact hu.trans (gronwallBound_mono (norm_nonneg _) (by positivity) K.coe_nonneg t.property.2)
    _ = _ := by
      by_cases hK : (K:ℝ) = 0
      · simp [hK,gronwallBound_K0]
      · rw [gronwallBound_of_K_ne_0 hK]
        rw [show 2*(K:ℝ)*η/(K:ℝ) = 2*η by field_simp]
        ring

/-- The continuous path is unique for each initial value and additive signal. -/
theorem AdditiveDriftWindowSolves.eq_of_same_input {n : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {R : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0} (hR : LipschitzWith K R)
    {z : Fin n → ℝ} {C X Y : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves hT R z C X) (hY : AdditiveDriftWindowSolves hT R z C Y) :
    X = Y := by
  have h := hX.norm_sub_le hR hY
  simp only [sub_self,norm_zero,mul_zero,zero_mul,add_zero] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h (norm_nonneg _)))

end LevyProbe
