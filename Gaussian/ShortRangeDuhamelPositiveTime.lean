module

public import Gaussian.ShortRangeDuhamel
public import Gaussian.ShortRangeForcedExistence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Variation of constants when the forcing is integrable at the initial time. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology
open scoped BigOperators Matrix Interval

namespace LevyProbe

/-- A forced path continuous at zero has the full Duhamel formula when the forcing
is merely integrable there and the classical equation holds on every positive subwindow. -/
theorem ShortRangeKernelOn.duhamel_of_positiveTime {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rate : ℝ → ι → ι → ℝ} {T : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn rate 0 T U)
    (hCont : ∀ i j, ContinuousOn (fun u => rate u i j) (Icc 0 T))
    (hSym : ∀ u ∈ Icc 0 T, ∀ i j, rate u i j = rate u j i)
    {g force : ℝ → ι → ℝ} (hg : ContinuousOn g (Icc 0 T))
    (hForce : ContinuousOn force (Ioc 0 T)) (hInt : IntervalIntegrable force volume 0 T)
    (hSol : ∀ s t : ℝ, 0 < s → t ≤ T → ShortRangeForcedSolutionOn rate force g (Icc s t))
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : ι) :
    g t i = (U 0 t).mulVec (g 0) i + ∫ u in (0:ℝ)..t, (U u t).mulVec (force u) i := by
  have h0 : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.2 (ht.1.trans ht.2)
  rcases ht.1.eq_or_lt with ht₀ | ht₀
  · rw [← ht₀,hU.initial 0 h0,Matrix.one_mulVec,intervalIntegral.integral_same,add_zero]
  let f (u : ℝ) := (U u t).mulVec (force u) i
  let p (u : ℝ) := (U u t).mulVec (g u) i
  have hRow (j : ι) : ContinuousOn (fun u => U u t i j) (Icc 0 t) :=
    fun u hu => (hU.hasDerivWithinAt_start hCont hSym ht i j hu).continuousWithinAt
  have hP : ContinuousOn p (Icc 0 t) := by
    unfold p Matrix.mulVec dotProduct
    refine continuousOn_finsetSum _ fun j _ => (hRow j).mul ?_
    exact (continuous_apply j).comp_continuousOn (hg.mono (Icc_subset_Icc_right ht.2))
  have hForceInt : IntegrableOn force (Ioc 0 t) volume :=
    hInt.1.mono_set (Ioc_subset_Ioc_right ht.2)
  have hFint : IntegrableOn f (Ioc 0 t) volume := by
    unfold f Matrix.mulVec dotProduct
    apply integrable_finsetSum
    intro j _
    let E : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hCoord : IntegrableOn (fun u => force u j) (Ioc 0 t) volume := E.integrable_comp hForceInt
    exact IntegrableOn.continuousOn_mul_of_subset (hRow j) hCoord isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hInt' : IntegrableOn f (uIcc 0 t) volume := by
    rw [uIcc_of_le ht.1,IntegrableOn,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hFint
  let J (s : ℝ) := ∫ u in s..t, f u
  have hJ : ContinuousOn J (Icc 0 t) := by
    rw [← uIcc_of_le ht.1]
    exact intervalIntegral.continuousOn_primitive_interval_left hInt'
  let q := projIcc (0:ℝ) t ht.1
  let S := {s : ℝ | g t i = p (q s).val+J (q s).val}
  have hPQ : Continuous (fun s : ℝ => p (q s).val+J (q s).val) :=
    ((continuousOn_iff_continuous_domRestrict.1 (hP.add hJ)).comp continuous_projIcc)
  have hS : IsClosed S := isClosed_eq continuous_const hPQ
  have hPos : Ioc (0:ℝ) t ⊆ S := by
    intro s hs
    have hsT : s ∈ Icc (0:ℝ) T := ⟨hs.1.le,hs.2.trans ht.2⟩
    have hF : ContinuousOn force (Icc s t) := hForce.mono fun _ hu => ⟨hs.1.trans_le hu.1,hu.2.trans ht.2⟩
    have h := hU.duhamel hCont hSym hsT ⟨hs.2,ht.2⟩ (hSol s t hs.1 ht.2) hF i
    change g t i = p (q s).val+J (q s).val
    rwa [show (q s).val = s from congrArg Subtype.val (projIcc_of_mem _ (Ioc_subset_Icc_self hs))]
  have h0cl : (0:ℝ) ∈ closure (Ioc (0:ℝ) t) := by
    rw [closure_Ioc ht₀.ne]
    exact left_mem_Icc.2 ht.1
  have h := closure_minimal hPos hS h0cl
  change g t i = p (q 0).val+J (q 0).val at h
  rwa [show (q 0).val = 0 from congrArg Subtype.val (projIcc_of_mem _ (left_mem_Icc.2 ht.1))] at h

end LevyProbe
