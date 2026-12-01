module

public import Gaussian.ShortRangeForcedStability
public import Gaussian.ShortRangeMaskedVariation
public import Gaussian.DysonCouplingProduct

/-! Stability of shortened paths in the initial label and the external force. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval NNReal

namespace LevyProbe

/-- Positivity and conservation of the finite kernel bound both terms of the forced
variation-of-constants formula. -/
theorem ShortRangeForcedSolutionOn.norm_le_initial_add_time_mul_force
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ℝ} (hab : a ≤ b)
    {R : ℝ → ι → ι → ℝ} {F x : ℝ → ι → ℝ}
    (hx : ShortRangeForcedSolutionOn R F x (Icc a b))
    (hR : ∀ i j, ContinuousOn (fun t => R t i j) (Icc a b))
    (hSym : ∀ t ∈ Icc a b, ∀ i j, R t i j = R t j i)
    (hPos : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ R t i j)
    (hF : ContinuousOn F (Icc a b)) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ t ∈ Icc a b, ‖F t‖ ≤ C) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖x t‖ ≤ ‖x a‖+(t-a)*C := by
  obtain ⟨U,hU⟩ := exists_shortRangeKernelOn hR
  have ha := left_mem_Icc.2 hab
  have hSub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hNonneg : 0 ≤ ‖x a‖+(t-a)*C :=
    add_nonneg (norm_nonneg _) (mul_nonneg (sub_nonneg.2 ht.1) hC)
  apply (pi_norm_le_iff_of_nonneg hNonneg).2
  intro i
  rw [Real.norm_eq_abs, hU.duhamel hR hSym ha ht
    (fun u hu => (hx u (hSub hu)).mono hSub) (hF.mono hSub) i]
  have hInit := hU.abs_mulVec_le hSym hPos ha ht
    (fun j => (show |x a j| ≤ ‖x a‖ from norm_le_pi_norm (x a) j)) i
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun u => (U u t).mulVec (F u) i) (a:=a) (b:=t) (C:=C) fun u hu => by
      have hu' : u ∈ Icc a t := Ioc_subset_Icc_self (by rwa [uIoc_of_le ht.1] at hu)
      rw [Real.norm_eq_abs]
      exact hU.abs_mulVec_le hSym hPos (hSub hu') ⟨hu'.2,ht.2⟩
        (fun j => (show |F u j| ≤ ‖F u‖ from norm_le_pi_norm (F u) j).trans (hBound u (hSub hu'))) i
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1), mul_comm C] at hInt
  exact (abs_add_le ..).trans (add_le_add hInit hInt)

/-- The common-signal shortened flow is contractive in the initial sup distance, plus
the time integral of the external-force difference. A sup bound for that force suffices. -/
theorem AdditiveDriftWindowSolves.norm_sub_le_initial_add_forcing
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (J : Fin n → Finset (Fin n))
    (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j) {N : ℝ} (hN : 0 ≤ N)
    {d e : Fin n → ℝ} {B F G X Y : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) d
      (B+dysonWindowSignalPrimitive hT F) X)
    (hY : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) e
      (B+dysonWindowSignalPrimitive hT G) Y)
    (hsX : ∀ t, StrictMono (X t)) (hsY : ∀ t, StrictMono (Y t)) :
    ‖X-Y‖ ≤ ‖d-e‖+T*‖F-G‖ := by
  let x := extendDysonWindowPath hT X
  let y := extendDysonWindowPath hT Y
  let f (t : ℝ) := extendDysonWindowPath hT F t - extendDysonWindowPath hT G t
  let R (t : ℝ) := shortRangeMaskedComparisonRate J N (x t) (y t)
  have hs := hX.shortRangeMasked_difference hT J N hY (fun t => (hsX t).injective)
    (fun t => (hsY t).injective)
  have hRate : Continuous R := continuous_shortRangeMaskedComparisonRate J N
    (continuous_extendDysonWindowPath hT X) (continuous_extendDysonWindowPath hT Y)
    (fun t => (hsX (projIcc 0 T hT t)).injective) (fun t => (hsY (projIcc 0 T hT t)).injective)
  have hR (i j : Fin n) : ContinuousOn (fun t => R t i j) (Icc 0 T) :=
    ((continuous_apply j).comp ((continuous_apply i).comp hRate)).continuousOn
  have hSym (t : ℝ) (_ : t ∈ Icc 0 T) (i j : Fin n) : R t i j = R t j i :=
    shortRangeMaskedComparisonRate_symm hJ N _ _ i j
  have hPos (t : ℝ) (_ : t ∈ Icc 0 T) (i j : Fin n) : 0 ≤ R t i j :=
    shortRangeMaskedComparisonRate_nonneg J hN (hsX (projIcc 0 T hT t)).monotone
      (hsY (projIcc 0 T hT t)).monotone i j
  have hInit : x 0-y 0 = d-e := by
    have h0 : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
    unfold x y
    rw [extendDysonWindowPath_of_mem hT _ h0,extendDysonWindowPath_of_mem hT _ h0,hX.initial,hY.initial]
  have hFor : ContinuousOn f (Icc 0 T) :=
    ((continuous_extendDysonWindowPath hT F).sub (continuous_extendDysonWindowPath hT G)).continuousOn
  have hBound (t : ℝ) (_ : t ∈ Icc 0 T) : ‖f t‖ ≤ ‖F-G‖ :=
    ContinuousMap.norm_coe_le_norm (F-G) (projIcc 0 T hT t)
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  have h := ShortRangeForcedSolutionOn.norm_le_initial_add_time_mul_force hT hs hR hSym hPos hFor
    (norm_nonneg _) hBound t.property
  change ‖extendDysonWindowPath hT X t.val-extendDysonWindowPath hT Y t.val‖ ≤
    ‖x 0-y 0‖+(t.val-0)*‖F-G‖ at h
  rw [extendDysonWindowPath_of_mem hT _ t.property,extendDysonWindowPath_of_mem hT _ t.property,
    hInit,sub_zero] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)) _)

/-- On any set of ordered solutions, the initial-label dependence is Lipschitz in the compact
path norm, with a bound independent of all lower gap thresholds. -/
theorem lipschitzOnWith_shortRangeMaskedInterpolation {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin n → Finset (Fin n)) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    {N : ℝ} (hN : 0 ≤ N) {A : Type*} [MetricSpace A]
    {L : ℝ≥0} {α : A → ℝ} (hα : LipschitzWith 1 α)
    {x₀ y₀ : Fin n → ℝ} {B : DysonWindowPath n T}
    {Z F : A → DysonWindowPath n T} {S : Set A} (hF : LipschitzWith L F)
    (hSol : ∀ a ∈ S, AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N)
      (dysonInterpolateInitial (α a) x₀ y₀) (B+dysonWindowSignalPrimitive hT (F a)) (Z a))
    (hSep : ∀ a ∈ S, ∀ t, StrictMono (Z a t)) :
    LipschitzOnWith ⟨‖x₀-y₀‖+T*L,by positivity⟩ Z S := by
  apply lipschitzOnWith_iff_dist_le_mul.2
  intro a ha b hb
  rw [dist_eq_norm]
  have h := (hSol a ha).norm_sub_le_initial_add_forcing hT J hJ hN (hSol b hb) (hSep a ha) (hSep b hb)
  have hInit : dysonInterpolateInitial (α a) x₀ y₀ - dysonInterpolateInitial (α b) x₀ y₀ =
      (α a-α b) • (x₀-y₀) := by
    funext i
    change (α a*x₀ i+(1-α a)*y₀ i)-(α b*x₀ i+(1-α b)*y₀ i) = (α a-α b)*(x₀ i-y₀ i)
    ring
  rw [hInit,norm_smul] at h
  have hLabels := hα.dist_le_mul a b
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at hLabels
  have hf := hF.dist_le_mul a b
  rw [dist_eq_norm] at hf
  calc
    _ ≤ ‖α a-α b‖*‖x₀-y₀‖+T*‖F a-F b‖ := h
    _ ≤ dist a b*‖x₀-y₀‖+T*(L*dist a b) := add_le_add
      (mul_le_mul_of_nonneg_right hLabels (norm_nonneg _)) (mul_le_mul_of_nonneg_left hf hT)
    _ = _ := by
      change _ = (‖x₀-y₀‖+T*(L:ℝ))*dist a b
      ring

end LevyProbe
