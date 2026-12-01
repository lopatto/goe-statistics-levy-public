module

public import Gaussian.ShortRangePositiveTimeForcingTail
public import Gaussian.ShortRangeLabelFTC

/-! Exact label integration transports homogeneous kernel estimates to the shortened endpoints. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped unitInterval BigOperators Matrix Interval

namespace LevyProbe

/-- A uniform almost-everywhere approximation to the label derivative gives the
same approximation to the difference of the endpoint values. -/
theorem abs_shortRange_labelEndpoints_sub_le_of_ae
    {d : ℝ → ℝ} (hInt : IntervalIntegrable d volume 0 1) {v z C : ℝ}
    (hFTC : ∫ a in (0:ℝ)..1, d a = v)
    (hClose : ∀ᵐ a : ℝ ∂volume.restrict (Ioo (0:ℝ) 1), |d a-z| ≤ C) :
    |v-z| ≤ C := by
  have hb : ∀ᵐ a : ℝ ∂volume.restrict (uIoc (0:ℝ) 1), ‖d a-z‖ ≤ C := by
    rw [uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1),← restrict_Ioo_eq_restrict_Ioc]
    exact hClose.mono fun _ h => by simpa only [Real.norm_eq_abs] using h
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    ((ae_restrict_iff' measurableSet_uIoc).1 hb)
  rw [intervalIntegral.integral_sub hInt intervalIntegrable_const,hFTC,intervalIntegral.integral_const] at h
  simpa only [sub_zero,one_smul,abs_one,mul_one,one_mul,Real.norm_eq_abs] using h

/-- The actual parabolic label derivative, with its supported exterior force,
transfers a uniform homogeneous-kernel approximation to the endpoint difference.
Only the derivative and its FTC are integrated in the label. -/
theorem abs_shortRange_labelEndpoints_sub_le_of_positiveTime_forcing_tail
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin n → Finset (Fin n)) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j) (N : ℝ)
    {Z : I → DysonWindowPath n T} {D : ℝ → DysonWindowPath n T}
    {S : Set I} (hS : MeasurableSet S) (hFull : ∀ᵐ a : I, a ∈ S)
    (hOrdered : ∀ a ∈ S, ∀ t, StrictMono (Z a t))
    {ξ : I → ℝ → Fin n → ℝ} (core : Finset (Fin n)) {bound leakage error z : ℝ} (hBound : 0 ≤ bound)
    {d : Fin n → ℝ} (t : Icc (0:ℝ) T) (i : Fin n)
    (hInt : IntervalIntegrable (fun a => D a t i) volume 0 1)
    (hFTC : ∫ a in (0:ℝ)..1, D a t i = Z 1 t i-Z 0 t i)
    (hForce : ∀ a ∈ S, ContinuousOn (ξ a) (Ioc 0 T) ∧ IntervalIntegrable (ξ a) volume 0 T ∧
      (∀ u ∈ Ioc 0 T, ∀ j ∈ core, ξ a u j = 0) ∧
      ∀ u ∈ Ioc 0 T, ∀ j ∉ core, |ξ a u j| ≤ bound)
    (hLabel : ∀ a ∈ S, a.val ∈ Ioo (0:ℝ) 1 →
      D a.val ⟨0,left_mem_Icc.2 hT⟩ = d ∧
      ∀ s r : ℝ, 0 < s → r ≤ T →
        ShortRangeForcedSolutionOn (fun u => shortRangeMaskedComparisonRate J N
          (extendDysonWindowPath hT (Z a) u) (extendDysonWindowPath hT (Z a) u)) (ξ a)
          (extendDysonWindowPath hT (D a.val)) (Icc s r))
    (hKernel : ∀ a ∈ S, a.val ∈ Ioo (0:ℝ) 1 →
      ∃ U, ShortRangeKernelOn (fun u => shortRangeMaskedComparisonRate J N
        (extendDysonWindowPath hT (Z a) u) (extendDysonWindowPath hT (Z a) u)) 0 T U ∧
        (∀ u ∈ Ioc 0 t.val, (∑ j ∈ Finset.univ \ core, |U u t.val i j|) ≤ leakage) ∧
        |(U 0 t.val).mulVec d i-z| ≤ error) :
    |Z 1 t i-Z 0 t i-z| ≤ t.val*(leakage*bound)+error := by
  apply abs_shortRange_labelEndpoints_sub_le_of_ae hInt hFTC
  let q := projIcc (0:ℝ) 1 zero_le_one
  filter_upwards [ae_projIcc_mem_of_ae_unitInterval hS hFull,ae_restrict_mem measurableSet_Ioo] with b hb hbi
  let a := q b
  have hq : a.val = b := congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self hbi))
  have ha : a.val ∈ Ioo (0:ℝ) 1 := hq.symm ▸ hbi
  let p := extendDysonWindowPath hT (Z a)
  let R (u : ℝ) := shortRangeMaskedComparisonRate J N (p u) (p u)
  have hP : Continuous p := continuous_extendDysonWindowPath hT (Z a)
  have hStrict (u : ℝ) : StrictMono (p u) := hOrdered a hb (projIcc 0 T hT u)
  have hRC : Continuous R := continuous_shortRangeMaskedComparisonRate J N hP hP
    (fun u => (hStrict u).injective) (fun u => (hStrict u).injective)
  have hCont (j k : Fin n) : ContinuousOn (fun u => R u j k) (Icc 0 T) :=
    ((continuous_apply k).comp ((continuous_apply j).comp hRC)).continuousOn
  have hSym (u : ℝ) (_ : u ∈ Icc 0 T) (j k : Fin n) : R u j k = R u k j :=
    shortRangeMaskedComparisonRate_symm hJ N (p u) (p u) j k
  obtain ⟨U,hU,hMass,hClose⟩ := hKernel a hb ha
  obtain ⟨hContF,hIntF,hZero,hBnd⟩ := hForce a hb
  obtain ⟨hInit,hSol⟩ := hLabel a hb ha
  have hFC : ContinuousOn (extendDysonWindowPath hT (D a.val)) (Icc 0 T) :=
    (continuous_extendDysonWindowPath hT (D a.val)).continuousOn
  have hDiff := hU.abs_sub_evolution_le_of_positiveTime_forcing_tail hCont hSym hFC
    hContF hIntF hSol t.property i core hBound hMass hZero hBnd
  rw [extendDysonWindowPath_of_mem hT _ t.property,
    extendDysonWindowPath_of_mem hT _ (left_mem_Icc.2 hT),hInit,hq] at hDiff
  exact (abs_sub_le _ _ _).trans (add_le_add hDiff hClose)

end LevyProbe
