module

public import Gaussian.ShortRangeCappedWindowFamily
public import Gaussian.ShortRangeForcedExistence

/-! Subtracting the two masked Dyson integral equations gives an exact forced linear equation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology
open scoped BigOperators Interval

namespace LevyProbe

/-- Two-array comparison rates for one fixed interaction mask. -/
def shortRangeMaskedComparisonRate {ι : Type*} [DecidableEq ι] (J : ι → Finset ι)
    (N : ℝ) (x y : ι → ℝ) (i j : ι) : ℝ :=
  if j ∈ J i then N⁻¹*((x i-x j)*(y i-y j))⁻¹ else 0

theorem shortRangeMaskedComparisonRate_symm {ι : Type*} [DecidableEq ι]
    {J : ι → Finset ι} (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    (N : ℝ) (x y : ι → ℝ) (i j : ι) :
    shortRangeMaskedComparisonRate J N x y i j = shortRangeMaskedComparisonRate J N x y j i := by
  unfold shortRangeMaskedComparisonRate
  by_cases h : j ∈ J i
  · rw [ite_eq_left h,ite_eq_left ((hJ i j).1 h),
      show (x i-x j)*(y i-y j) = (x j-x i)*(y j-y i) by ring]
  · rw [ite_eq_right h,ite_eq_right (fun hh => h ((hJ i j).2 hh))]

theorem shortRangeMaskedComparisonRate_nonneg {ι : Type*} [LinearOrder ι]
    (J : ι → Finset ι) {N : ℝ} (hN : 0 ≤ N) {x y : ι → ℝ} (hx : Monotone x) (hy : Monotone y)
    (i j : ι) : 0 ≤ shortRangeMaskedComparisonRate J N x y i j := by
  unfold shortRangeMaskedComparisonRate
  split
  · apply mul_nonneg (inv_nonneg.2 hN)
    apply inv_nonneg.2
    rcases le_total i j with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hx h)) (sub_nonpos.2 (hy h))
    · exact mul_nonneg (sub_nonneg.2 (hx h)) (sub_nonneg.2 (hy h))
  · exact le_rfl

/-- Reciprocal differences factor into the comparison generator with no loss on missing edges. -/
theorem shortRangeMaskedDysonRepulsion_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ι → Finset ι) (N : ℝ) {x y : ι → ℝ} (hx : Function.Injective x) (hy : Function.Injective y) :
    shortRangeMaskedDysonRepulsion J N x-shortRangeMaskedDysonRepulsion J N y =
      shortRangeGenerator (shortRangeMaskedComparisonRate J N x y) (x-y) := by
  funext i
  change N⁻¹ * (∑ j ∈ J i, (x i-x j)⁻¹) - N⁻¹ * (∑ j ∈ J i, (y i-y j)⁻¹) =
    ∑ j, shortRangeMaskedComparisonRate J N x y i j * ((x j-y j)-(x i-y i))
  rw [← mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
  simp only [shortRangeMaskedComparisonRate,ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  have hJ : Finset.univ.filter (fun j => j ∈ J i) = J i := by ext j; simp
  rw [hJ]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst j
    simp
  · have hX : x i-x j ≠ 0 := sub_ne_zero.2 fun h => e (hx h)
    have hY : y i-y j ≠ 0 := sub_ne_zero.2 fun h => e (hy h)
    field_simp [hX,hY]
    ring

/-- Comparison rates are continuous along any pair of continuous simple configurations. -/
theorem continuous_shortRangeMaskedComparisonRate {ι A : Type*} [DecidableEq ι]
    [TopologicalSpace A] (J : ι → Finset ι) (N : ℝ) {x y : A → ι → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hX : ∀ p, Function.Injective (x p))
    (hY : ∀ p, Function.Injective (y p)) :
    Continuous (fun p => shortRangeMaskedComparisonRate J N (x p) (y p)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases h : j ∈ J i
  · by_cases e : i = j
    · subst j
      simpa only [shortRangeMaskedComparisonRate,ite_eq_left h,sub_self,mul_zero,inv_zero] using
        (continuous_const : Continuous (fun _ : A => (0:ℝ)))
    · simp only [shortRangeMaskedComparisonRate,ite_eq_left h]
      have hx' (k : ι) := (continuous_apply k).comp hx
      have hy' (k : ι) := (continuous_apply k).comp hy
      refine ((((hx' i).sub (hx' j)).mul ((hy' i).sub (hy' j))).inv₀ ?_).const_mul _
      intro p
      exact mul_ne_zero (sub_ne_zero.2 fun h => e (hX p h)) (sub_ne_zero.2 fun h => e (hY p h))
  · simpa only [shortRangeMaskedComparisonRate,ite_eq_right h] using
      (continuous_const : Continuous (fun _ : A => (0:ℝ)))

private theorem continuous_shortRangeMaskedDysonRepulsion_along {ι A : Type*} [DecidableEq ι]
    [TopologicalSpace A] (J : ι → Finset ι) (N : ℝ) {x : A → ι → ℝ}
    (hx : Continuous x) (hX : ∀ p, Function.Injective (x p)) :
    Continuous (fun p => shortRangeMaskedDysonRepulsion J N (x p)) := by
  apply continuous_pi
  intro i
  unfold shortRangeMaskedDysonRepulsion
  apply Continuous.const_mul
  refine continuous_finsetSum _ fun j _ => ?_
  by_cases e : i = j
  · subst j
    simp only [sub_self,inv_zero]
    exact continuous_const
  · refine (((continuous_apply i).comp hx).sub ((continuous_apply j).comp hx)).inv₀ fun p => ?_
    exact sub_ne_zero.2 fun h => e (hX p h)

/-- The difference between two shortened paths driven by the same noise, with distinct external
forces, solves exactly the two-array forced comparison equation on the whole compact window. -/
theorem AdditiveDriftWindowSolves.shortRangeMasked_difference
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (J : Fin n → Finset (Fin n)) (N : ℝ)
    {d e : Fin n → ℝ} {B F G X Y : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) d
      (B+dysonWindowSignalPrimitive hT F) X)
    (hY : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) e
      (B+dysonWindowSignalPrimitive hT G) Y)
    (hsX : ∀ t, Function.Injective (X t)) (hsY : ∀ t, Function.Injective (Y t)) :
    ShortRangeForcedSolutionOn
      (fun v => shortRangeMaskedComparisonRate J N (extendDysonWindowPath hT X v) (extendDysonWindowPath hT Y v))
      (fun v => extendDysonWindowPath hT F v - extendDysonWindowPath hT G v)
      (fun v => extendDysonWindowPath hT X v - extendDysonWindowPath hT Y v) (Icc 0 T) := by
  let R := shortRangeMaskedDysonRepulsion J N
  let x := extendDysonWindowPath hT X
  let y := extendDysonWindowPath hT Y
  let f := extendDysonWindowPath hT F
  let g := extendDysonWindowPath hT G
  let H (v : ℝ) := (R (x v)-R (y v))+(f v-g v)
  have hx : Continuous (fun v => R (x v)) := continuous_shortRangeMaskedDysonRepulsion_along J N
    (continuous_extendDysonWindowPath hT X) (fun t => hsX (projIcc 0 T hT t))
  have hy : Continuous (fun v => R (y v)) := continuous_shortRangeMaskedDysonRepulsion_along J N
    (continuous_extendDysonWindowPath hT Y) (fun t => hsY (projIcc 0 T hT t))
  have hf : Continuous f := continuous_extendDysonWindowPath hT F
  have hg : Continuous g := continuous_extendDysonWindowPath hT G
  have hH : Continuous H := (hx.sub hy).add (hf.sub hg)
  have hEq (v : ℝ) (hv : v ∈ Icc 0 T) : x v-y v = (d-e)+∫ u in (0:ℝ)..v,H u := by
    let t : Icc (0:ℝ) T := ⟨v,hv⟩
    have h₁ := hX t
    have h₂ := hY t
    change X t = d + ((B t+dysonWindowSignalPrimitive hT F t) -
      (B ⟨0,left_mem_Icc.2 hT⟩+dysonWindowSignalPrimitive hT F ⟨0,left_mem_Icc.2 hT⟩)) +
      ∫ u in (0:ℝ)..v, R (x u) at h₁
    change Y t = e + ((B t+dysonWindowSignalPrimitive hT G t) -
      (B ⟨0,left_mem_Icc.2 hT⟩+dysonWindowSignalPrimitive hT G ⟨0,left_mem_Icc.2 hT⟩)) +
      ∫ u in (0:ℝ)..v, R (y u) at h₂
    rw [dysonWindowSignalPrimitive_zero,add_zero] at h₁ h₂
    change extendDysonWindowPath hT X v-extendDysonWindowPath hT Y v = _
    rw [extendDysonWindowPath_of_mem hT X hv,extendDysonWindowPath_of_mem hT Y hv,h₁,h₂]
    have hInt : (∫ u in (0:ℝ)..v,H u) = ((∫ u in (0:ℝ)..v,R (x u))-(∫ u in (0:ℝ)..v,R (y u)) +
        (dysonWindowSignalPrimitive hT F t-dysonWindowSignalPrimitive hT G t)) := by
      calc
        _ = (∫ u in (0:ℝ)..v, R (x u)-R (y u)) + ∫ u in (0:ℝ)..v, f u-g u :=
          intervalIntegral.integral_add ((hx.sub hy).intervalIntegrable 0 v) ((hf.sub hg).intervalIntegrable 0 v)
        _ = _ := congrArg₂ (·+·)
          (intervalIntegral.integral_sub (hx.intervalIntegrable 0 v) (hy.intervalIntegrable 0 v))
          (intervalIntegral.integral_sub (hf.intervalIntegrable 0 v) (hg.intervalIntegrable 0 v))
    rw [hInt]
    abel
  intro v hv
  have hD := (intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable 0 v)
    hH.aestronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt).const_add (d-e)
  have hDeriv := hD.hasDerivWithinAt.congr_of_mem hEq hv
  have hDrift : R (x v)-R (y v) = shortRangeGenerator (shortRangeMaskedComparisonRate J N (x v) (y v)) (x v-y v) :=
    shortRangeMaskedDysonRepulsion_sub J N (hsX (projIcc 0 T hT v)) (hsY (projIcc 0 T hT v))
  change HasDerivWithinAt (fun t => x t-y t) (H v) (Icc 0 T) v at hDeriv
  unfold H at hDeriv
  rwa [hDrift] at hDeriv

end LevyProbe
