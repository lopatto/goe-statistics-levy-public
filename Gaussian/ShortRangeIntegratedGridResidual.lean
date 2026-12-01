module

public import Gaussian.ShortRangeWeightedGridResidualLimit
public import Gaussian.ShortRangeFiniteVariationGrid

/-! The left rectangle and noise residuals for actual integrated drift paths. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval NNReal Topology

namespace LevyProbe

/-- A uniformly bounded drift has an interval integral bounded by the local grid width. -/
theorem abs_shortRange_boundedTimeIntegral_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℝ≥0} (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (ha : ∀ k, t k 0 = a) (hb : ∀ k, t k (m k) = b) {M : ℝ}
    (f : ℝ → Ω → ℝ) (hBound : ∀ᵐ ω ∂P, ∀ u ∈ Icc (a:ℝ) b, |f u ω| ≤ M)
    (k j : ℕ) (hj : j < m k) :
    ∀ᵐ ω ∂P, |∫ u in (t k j : ℝ)..(t k (j+1) : ℝ), f u ω| ≤
      M*((t k (j+1):ℝ)-t k j) := by
  have hStep : (t k j : ℝ) ≤ t k (j+1) := by exact_mod_cast ht k (Nat.le_succ j)
  have hLeft : (a:ℝ) ≤ t k j := by
    have h := ht k (Nat.zero_le j)
    rw [ha k] at h
    exact_mod_cast h
  have hRight : (t k (j+1):ℝ) ≤ b := by
    have h := ht k hj
    rw [hb k] at h
    exact_mod_cast h
  filter_upwards [hBound] with ω hB
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => f u ω) (a := (t k j : ℝ)) (b := (t k (j+1) : ℝ)) (C := M) fun u hu => by
      rw [uIoc_of_le hStep] at hu
      rw [Real.norm_eq_abs]
      exact hB u ⟨hLeft.trans hu.1.le,hu.2.trans hRight⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hStep)] using h

/-- Measurable bounded drift values and their local time integrals are integrable. -/
theorem integrable_shortRange_grid_time_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℝ≥0} (f : ℝ → Ω → ℝ) (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ)
    (ht : ∀ k, Monotone (t k)) (ha : ∀ k, t k 0 = a) (hb : ∀ k, t k (m k) = b)
    {M : ℝ} (hBound : ∀ᵐ ω ∂P, ∀ u ∈ Icc (a:ℝ) b, |f u ω| ≤ M)
    (hMeas : ∀ k j, j < m k → AEMeasurable (f (t k j)) P)
    (hIntMeas : ∀ k j, j < m k → AEMeasurable (fun ω =>
      ∫ u in (t k j : ℝ)..(t k (j+1) : ℝ), f u ω) P) (k j : ℕ) (hj : j < m k) :
    Integrable (fun ω => ∫ u in (t k j : ℝ)..(t k (j+1) : ℝ), f u ω) P ∧ Integrable (f (t k j)) P := by
  refine ⟨Integrable.of_bound (hIntMeas k j hj).aestronglyMeasurable (M*((t k (j+1):ℝ)-t k j)) ?_,
    Integrable.of_bound (hMeas k j hj).aestronglyMeasurable M ?_⟩
  · simpa only [Real.norm_eq_abs] using abs_shortRange_boundedTimeIntegral_grid t m ht ha hb f hBound k j hj
  · have hLeft := ht k (Nat.zero_le j)
    have hRight := ht k hj.le
    rw [ha k] at hLeft
    rw [hb k] at hRight
    have hT : (t k j : ℝ) ∈ Icc (a:ℝ) b := ⟨by exact_mod_cast hLeft, by exact_mod_cast hRight⟩
    exact hBound.mono fun ω h => by simpa only [Real.norm_eq_abs] using h _ hT

/-- `universalityperturbation2`: for bounded continuous amplitude and position drifts,
the scalar weighted residual budget of the integrated path tends to zero in expectation. -/
theorem tendsto_integral_sum_shortRangeIntegratedGridResidual {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {a b : ℝ≥0} (hab : a ≤ b) (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ)
    (ht : ∀ k, Monotone (t k)) (hLeft : ∀ k, t k 0 = a) (hRight : ∀ k, t k (m k) = b)
    {μ : ℕ → ℝ} (hμ : Tendsto μ atTop (𝓝 0))
    (hMesh : ∀ k j, j < m k → ((t k (j+1) : ℝ) - t k j) ≤ μ k)
    (d r : ℝ → Ω → ℝ) {M σ : ℝ} (hM : 0 ≤ M)
    (hdC : ∀ᵐ ω ∂P, ContinuousOn (fun u => d u ω) (Icc (a:ℝ) b))
    (hrC : ∀ᵐ ω ∂P, ContinuousOn (fun u => r u ω) (Icc (a:ℝ) b))
    (hdB : ∀ᵐ ω ∂P, ∀ u ∈ Icc (a:ℝ) b, |d u ω| ≤ M)
    (hrB : ∀ᵐ ω ∂P, ∀ u ∈ Icc (a:ℝ) b, |r u ω| ≤ M)
    (hdM : ∀ k j, j < m k → AEMeasurable (d (t k j)) P)
    (hrM : ∀ k j, j < m k → AEMeasurable (r (t k j)) P)
    (hdI : ∀ k j, j < m k → AEMeasurable (fun ω => ∫ u in (t k j : ℝ)..(t k (j+1) : ℝ), d u ω) P)
    (hrI : ∀ k j, j < m k → AEMeasurable (fun ω => ∫ u in (t k j : ℝ)..(t k (j+1) : ℝ), r u ω) P) :
    let V (k j : ℕ) (ω : Ω) := ∫ u in (t k j : ℝ)..(t k (j+1) : ℝ), d u ω
    let A (k j : ℕ) (ω : Ω) := ∫ u in (t k j : ℝ)..(t k (j+1) : ℝ), r u ω
    Tendsto (fun k => ∫ ω, ∑ j ∈ Finset.range (m k), shortRangeWeightedStepResidual
      ((t k (j+1):ℝ)-t k j) (V k j ω) (d (t k j) ω)
      (σ*(B (t k (j+1)) ω - B (t k j) ω)) (A k j ω) (r (t k j) ω) ∂P) atTop (𝓝 0) := by
  intro V A
  let _ : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hT : ∀ k, Monotone (fun j => (t k j : ℝ)) := fun k _ _ h => by exact_mod_cast ht k h
  have hAB : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hMesh' (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k in atTop, ∀ j < m k,
      (t k (j+1):ℝ)-t k j < δ := (hμ.eventually_lt_const hδ).mono fun k hk j hj =>
        (hMesh k j hj).trans_lt hk
  have hError (f : ℝ → Ω → ℝ) (hC : ∀ᵐ ω ∂P, ContinuousOn (fun u => f u ω) (Icc (a:ℝ) b))
      (hB : ∀ᵐ ω ∂P, ∀ u ∈ Icc (a:ℝ) b, |f u ω| ≤ M) (hM : ∀ k j, j < m k → AEMeasurable (f (t k j)) P)
      (hI : ∀ k j, j < m k → AEMeasurable
        (fun ω => ∫ u in (t k j : ℝ)..(t k (j+1) : ℝ), f u ω) P) :
      Tendsto (fun k => ∫ ω, ∑ j ∈ Finset.range (m k),
        |(∫ u in (t k j : ℝ)..(t k (j+1) : ℝ), f u ω) - f (t k j) ω*((t k (j+1):ℝ)-t k j)| ∂P)
        atTop (𝓝 0) := by
    apply tendsto_integral_sum_shortRange_finiteVariationError hAB f hC hB
      (fun k j => (t k j : ℝ)) m hT (fun k => congrArg NNReal.toReal (hLeft k))
      (fun k => congrArg NNReal.toReal (hRight k)) hMesh'
    intro k j hj
    have hm := (hI k j hj).sub ((hM k j hj).mul (aemeasurable_const : AEMeasurable
      (fun _ : Ω => (t k (j+1):ℝ)-t k j) P))
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.mul_apply] using hm.aestronglyMeasurable.norm
  have hDInt := integrable_shortRange_grid_time_drift d t m ht hLeft hRight hdB hdM hdI
  have hRInt := integrable_shortRange_grid_time_drift r t m ht hLeft hRight hrB hrM hrI
  exact tendsto_integral_sum_shortRangeWeightedStepResidual hB hab t m ht hLeft hRight hμ hMesh
    V (fun k j => d (t k j)) A (fun k j => r (t k j)) (fun k j hj => (hDInt k j hj).1)
    (fun k j hj => (hDInt k j hj).2) (fun k j hj => (hRInt k j hj).2) hrI (σ := σ) hM
    (fun k j hj => abs_shortRange_boundedTimeIntegral_grid t m ht hLeft hRight r hrB k j hj)
    (hError d hdC hdB hdM hdI) (hError r hrC hrB hrM hrI)

end LevyProbe
