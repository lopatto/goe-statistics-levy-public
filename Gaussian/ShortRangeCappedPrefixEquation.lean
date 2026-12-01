module

public import Gaussian.DysonClusterCappedDrift
public import Gaussian.ShortRangeInitialCapSafe
import Mathlib.Tactic.Abel

/-! Before the cap exits, the compatible window paths obey the original reciprocal equation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval NNReal

namespace LevyProbe

/-- On a subinterval, subtracting the additive signal leaves exactly the
integral of the continuous drift, coordinate by coordinate. -/
theorem AdditiveDriftWindowSolves.sub_signal_eq_integral {n : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {R : (Fin n → ℝ) → Fin n → ℝ} (hR : Continuous R)
    {z : Fin n → ℝ} {W X : DysonWindowPath n T} (hX : AdditiveDriftWindowSolves hT R z W X)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (i : Fin n) :
    (extendDysonWindowPath hT X b i-extendDysonWindowPath hT W b i)-
      (extendDysonWindowPath hT X a i-extendDysonWindowPath hT W a i) =
        ∫ s in a..b, R (extendDysonWindowPath hT X s) i := by
  let F (s : ℝ) := R (extendDysonWindowPath hT X s)
  have hF : Continuous F := hR.comp (continuous_extendDysonWindowPath hT X)
  have hAdj : (∫ v in (0:ℝ)..a, F v)+(∫ v in a..b, F v) = ∫ v in (0:ℝ)..b, F v :=
    intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 a) (hF.intervalIntegrable a b)
  have hVec : (extendDysonWindowPath hT X b-extendDysonWindowPath hT W b)-
      (extendDysonWindowPath hT X a-extendDysonWindowPath hT W a) = ∫ s in a..b, F s := by
    rw [extendDysonWindowPath_of_mem hT X hb,extendDysonWindowPath_of_mem hT W hb,
      extendDysonWindowPath_of_mem hT X ha,extendDysonWindowPath_of_mem hT W ha,hX ⟨a,ha⟩,hX ⟨b,hb⟩]
    change _ + _ + (∫ v in (0:ℝ)..b, F v) - _ - (_ + _ + (∫ v in (0:ℝ)..a, F v) - _) = _
    rw [← hAdj]
    abel
  have hI : IntervalIntegrable F volume a b := hF.intervalIntegrable a b
  have hProj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm hI
  exact (congrArg (fun v : Fin n → ℝ => v i) hVec).trans hProj.symm

/-- Every capped prefix before its first adjacent-gap exit satisfies the
actual masked reciprocal equation with the original additive signal. -/
theorem AdditiveDriftWindowSolves.shortRange_prefix_exact {n : ℕ} {T : ℝ} {hT : 0 ≤ T}
    (J : Fin (n+1) → Finset (Fin (n+1))) {N γ : ℝ} (hN : 0 < N) (hγ : 0 < γ)
    {z : Fin (n+1) → ℝ} {W X : DysonWindowPath (n+1) T}
    (hX : AdditiveDriftWindowSolves hT (shortRangeCappedRepulsion J N γ) z W X)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < dysonWindowFirstHit hT (dysonAdjacentGapBadSet n γ) X) (i : Fin (n+1)) :
    (extendDysonWindowPath hT X b i-extendDysonWindowPath hT W b i)-
      (extendDysonWindowPath hT X a i-extendDysonWindowPath hT W a i) =
      ∫ s in a..b, N⁻¹*(∑ j, (if j ∈ J i then (1:ℝ) else 0)/
        (extendDysonWindowPath hT X s i-extendDysonWindowPath hT X s j)) := by
  have hClose := isClosed_dysonAdjacentGapBadSet n γ
  have hb' : b ≤ T := hb.le.trans (dysonWindowFirstHit_mem_Icc hT hClose X).2
  have hC := (lipschitzWith_shortRangeCappedRepulsion J hN hγ).continuous
  rw [hX.sub_signal_eq_integral hC ⟨ha,hab.trans hb'⟩ ⟨ha.trans hab,hb'⟩ i]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro u hu
  let y := extendDysonWindowPath hT X u
  have hGood : y ∉ dysonAdjacentGapBadSet n γ :=
    dysonWindowFirstHit_state_not_mem_before hT hClose X (ha.trans hu.1) (hu.2.trans_lt hb)
  change shortRangeCappedRepulsion J N γ y i = N⁻¹*(∑ j, (if j ∈ J i then (1:ℝ) else 0)/(y i-y j))
  rw [shortRangeCappedRepulsion_eq_masked_of_safe J N hγ hGood]
  unfold shortRangeMaskedDysonRepulsion
  congr 1
  have hI (j : Fin (n+1)) : (if j ∈ J i then (1:ℝ) else 0)/(y i-y j) =
      if j ∈ J i then (y i-y j)⁻¹ else 0 := by
    by_cases hj : j ∈ J i <;> simp only [hj,ite_true,ite_false,one_div,zero_div]
  simp_rw [hI,← Finset.sum_filter]
  have hFilter : Finset.univ.filter (fun j => j ∈ J i) = J i := by ext j; simp
  rw [hFilter]

end LevyProbe
