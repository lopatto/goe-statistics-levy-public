module

public import Gaussian.ShortRangeRecenteredEquation
public import Gaussian.ShortRangeAnchoredDrift
public import Gaussian.DysonRankMeasurableDriver

/-! The actual shortened particle drift on the common Brownian path. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped NNReal

namespace LevyProbe

/-- A measurable compact particle path has jointly measurable
endpoint-clamped evaluations in time and the sample. -/
theorem measurable_shortRangeComparison_path_evaluation
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {T : ℝ≥0}
    (X : Ω → DysonWindowPath n T) (hX : Measurable X) :
    Measurable (fun a : ℝ × Ω => extendDysonWindowPath (NNReal.coe_nonneg T) (X a.2) a.1) := by
  let clock (t : ℝ) := projIcc (0:ℝ) (T:ℝ) (NNReal.coe_nonneg T) t
  have hClock : Measurable clock := continuous_projIcc.measurable
  let H (q : DysonWindowPath n T × Icc (0:ℝ) (T:ℝ)) := q.1 q.2
  have hH : Continuous H := continuous_eval
  exact hH.measurable.comp ((hX.comp measurable_snd).prodMk (hClock.comp measurable_fst))

/-- The raw particle drift observable in the comparison is measurable,
and it is continuous on each collision-free compact path. -/
theorem shortRangeComparison_actual_particle_drift_data
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {T : ℝ≥0}
    (J : Fin n → Finset (Fin n)) (N : ℝ) (X F : Ω → DysonWindowPath n T)
    (hX : Measurable X) (hF : Measurable F) :
    let z (t : ℝ) (ω : Ω) := extendDysonWindowPath (NNReal.coe_nonneg T) (X ω) t
    let f (t : ℝ) (ω : Ω) := extendDysonWindowPath (NNReal.coe_nonneg T) (F ω) t
    let r (t : ℝ) (ω : Ω) := shortRangeAnchoredDrift J N (z t ω) (f t ω) 0
    (∀ i, Measurable (fun q : ℝ × Ω => z q.1 q.2 i)) ∧
    (∀ i, Measurable (fun q : ℝ × Ω => r q.1 q.2 i)) ∧
    ∀ ω, X ω ∈ shortRangeDistinctParticlePaths n 0 T → ∀ i, Continuous (fun t => r t ω i) := by
  intro z f r
  have hZ := measurable_shortRangeComparison_path_evaluation X hX
  have hF' := measurable_shortRangeComparison_path_evaluation F hF
  refine ⟨fun i => (measurable_pi_apply i).comp hZ,?_,?_⟩
  · intro i
    exact measurable_shortRangeAnchoredDrift J N (fun q : ℝ × Ω => z q.1 q.2)
      (fun q : ℝ × Ω => f q.1 q.2) (fun _ => 0) hZ hF' measurable_const i
  · intro ω hDistinct i
    exact continuous_shortRangeAnchoredDrift J N (X ω) hDistinct (fun t => f t ω) (fun _ => 0)
      (continuous_extendDysonWindowPath _ (F ω)) continuous_const i

/-- On the actual shortened path, a two-time increment has the exact
common Brownian increment and the specified uncompensated comparison
drift. The exterior force is the one in the solved equation. -/
theorem AdditiveDriftWindowSolves.shortRange_comparison_sub_eq_integral
    {n : ℕ} {T : ℝ≥0} (J : Fin n → Finset (Fin n)) (N : ℝ)
    {initial : Fin n → ℝ} {W F X : DysonWindowPath n T}
    (hSolved : AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeMaskedDysonRepulsion J N) initial
      (W+dysonWindowSignalPrimitive (NNReal.coe_nonneg T) F) X)
    (hDistinct : X ∈ shortRangeDistinctParticlePaths n 0 T)
    (B : Fin n → ℝ≥0 → ℝ) (σ : ℝ)
    (hW : ∀ t : Icc (0:ℝ) (T:ℝ), ∀ i, W t i = σ*B i t.val.toNNReal)
    {s t : ℝ≥0} (hs : s ≤ t) (ht : t ≤ T) (i : Fin n) :
    let z (v : ℝ) := extendDysonWindowPath (NNReal.coe_nonneg T) X v
    let r (v : ℝ) := shortRangeAnchoredDrift J N (z v) (extendDysonWindowPath (NNReal.coe_nonneg T) F v) 0
    z t i-z s i = σ*(B i t-B i s)+(∫ v in (s:ℝ)..t, r v i) := by
  intro z r
  have hsT : (s:ℝ) ∈ Icc (0:ℝ) (T:ℝ) := ⟨s.coe_nonneg,NNReal.coe_le_coe.mpr (hs.trans ht)⟩
  have htT : (t:ℝ) ∈ Icc (0:ℝ) (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.mpr ht⟩
  have h := hSolved.shortRange_recentered_sub_eq_integral J N hDistinct hsT htT
    (fun _ => 0) (fun _ => 0) continuous_const (by simp) i
  dsimp only at h
  rw [extendDysonWindowPath_of_mem _ W hsT,extendDysonWindowPath_of_mem _ W htT,hW,hW] at h
  simp only [Real.toNNReal_coe,sub_zero] at h
  unfold r shortRangeAnchoredDrift
  simp only [sub_zero]
  rw [mul_sub]
  exact h

/-- The compact analysis prefix is the actual restriction at all
dates in the interval. -/
def shortRangeComparisonWindowPrefix {n : ℕ} {T : ℝ≥0} (t : ℝ≥0)
    (X : DysonWindowPath n T) : DysonWindowPath n t :=
  if ht : t ≤ T then restrictDysonWindowPath (NNReal.coe_le_coe.mpr ht) X else 0

/-- The adapted actual restrictions supply the prefix and position
inputs to the product-filtration comparison. -/
theorem shortRangeComparison_actual_prefix_data
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {T : ℝ≥0}
    (ℱ : Filtration ℝ≥0 mΩ) (X : Ω → DysonWindowPath n T)
    (hX : ∀ᵐ ω ∂P, X ω ∈ shortRangeDistinctParticlePaths n 0 T)
    (hPrefix : ∀ (t : ℝ≥0) (ht : t ≤ T), Measurable[ℱ t] (fun ω =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr ht) (X ω)))
    (t : ℝ≥0) (ht : t ≤ T) :
    Measurable[ℱ t] (fun ω => extendDysonWindowPath (NNReal.coe_nonneg T) (X ω) t) ∧
    Measurable[ℱ t] (fun ω => shortRangeComparisonWindowPrefix t (X ω)) ∧
    ∀ᵐ ω ∂P, X ω ∈ shortRangeDistinctParticlePaths n 0 T ∧
      shortRangeComparisonWindowPrefix t (X ω) ∈ shortRangeDistinctParticlePaths n 0 t ∧
      ∀ u (hu : u ∈ Icc (0:ℝ) (t:ℝ)),
        X ω ⟨u,Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht) hu⟩ =
          shortRangeComparisonWindowPrefix t (X ω) ⟨u,hu⟩ := by
  refine ⟨measurable_extendDysonWindowPath_of_adapted_prefix X hPrefix t,?_,?_⟩
  · simpa only [shortRangeComparisonWindowPrefix,dite_eq_left ht] using hPrefix t ht
  · filter_upwards [hX] with ω hw
    refine ⟨hw,?_,?_⟩
    · rw [shortRangeComparisonWindowPrefix,dite_eq_left ht]
      intro u
      exact hw ⟨u.val,Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht) u.property⟩
    · intro u hu
      rw [shortRangeComparisonWindowPrefix,dite_eq_left ht]
      rfl

end LevyProbe
