module

public import Gaussian.MatrixBrownianNoncollisionSampling
public import Gaussian.MatrixBrownianNoncollisionExpectation
import Mathlib.MeasureTheory.Measure.Continuity

/-! The stopped-log expectation bound implies noncollision inside the norm cap. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace LevyProbe

/-- A uniform bound for late sampled exits below one threshold also bounds the continuous
collision event inside the norm cap. Only pathwise continuity and mesh density are needed. -/
theorem measure_vandermondeCollision_le_of_gridStop {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → UpperEntries n} (hX : ∀ᵐ ω ∂P, Continuous (X · ω))
    {T : ℝ≥0} {R a : ℝ} (ha : 0 < a)
    (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hStart : ∀ k, t k 0 = 0) (hEnd : ∀ k, t k (m k) = T)
    (hMesh : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ k in atTop, ∀ j < m k, t k (j+1) - t k j ≤ δ)
    {c : ℝ≥0∞}
    (hProb : ∀ᶠ k in atTop, P {ω |
      let Good (j : ℕ) := X (t k j) ω ∈ dysonLogSafeSet n R a
      ascendingGOEVandermondeSq (X (t k (dysonGridStopIndex Good (m k))) ω) < a} ≤ c) :
    P {ω | (∀ u ≤ T, ‖X u ω‖ ≤ R) ∧ ∃ u ≤ T, ascendingGOEVandermondeSq (X u ω) = 0} ≤ c := by
  let E (k : ℕ) : Set Ω := {ω |
    let Good (j : ℕ) := X (t k j) ω ∈ dysonLogSafeSet n R a
    ascendingGOEVandermondeSq (X (t k (dysonGridStopIndex Good (m k))) ω) < a}
  let H (N : ℕ) : Set Ω := {ω | ∀ k ≥ N, ω ∈ E k}
  have hMono : Monotone H := fun i j hij ω h k hk => h k (hij.trans hk)
  have hAFE :
      {ω | (∀ u ≤ T, ‖X u ω‖ ≤ R) ∧ ∃ u ≤ T, ascendingGOEVandermondeSq (X u ω) = 0} ≤ᵐ[P]
        ⋃ N, H N := by
    filter_upwards [hX] with ω hω hw
    have he := eventually_ascendingGOEVandermondeSq_gridStop_lt_of_collision
      hω ha hw.1 hw.2 t m ht hStart hEnd hMesh
    have hE : ∀ᶠ k in atTop, ω ∈ E k := he
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hE
    exact Set.mem_iUnion.2 ⟨N, hN⟩
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 hProb
  calc
    _ ≤ P (⋃ N, H N) := measure_mono_ae hAFE
    _ = ⨆ N, P (H N) := hMono.measure_iUnion
    _ ≤ c := iSup_le fun N =>
      (measure_mono (show H N ⊆ E (max N J) from fun ω ho => ho _ (le_max_left _ _))).trans
        (hJ _ (le_max_right _ _))

/-- A lower bound for the expected clipped stop, uniform in the lower threshold, rules out
a continuous collision inside the norm cap. `MatrixBrownianNoncollisionRandomInitial`
applies this criterion. -/
theorem measure_vandermondeCollision_eq_zero_of_clippedExpectations {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → UpperEntries n} (hX : ∀ᵐ ω ∂P, Continuous (X · ω))
    {T : ℝ≥0} {R b L : ℝ} (hb : 1 ≤ b)
    (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hStart : ∀ k, t k 0 = 0) (hEnd : ∀ k, t k (m k) = T)
    (hMesh : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ k in atTop, ∀ j < m k, t k (j+1) - t k j ≤ δ)
    (hMeas : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ k, AEMeasurable (fun ω =>
      let Good (j : ℕ) := X (t k j) ω ∈ dysonLogSafeSet n R a
      X (t k (dysonGridStopIndex Good (m k))) ω) P)
    (hMean : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ᶠ k in atTop,
      L ≤ ∫ ω, let Good (j : ℕ) := X (t k j) ω ∈ dysonLogSafeSet n R a
        clippedDysonLogVandermonde (a/2) b
          (ascendingGOEEigenvalue (X (t k (dysonGridStopIndex Good (m k))) ω)) ∂P) :
    P {ω | (∀ u ≤ T, ‖X u ω‖ ≤ R) ∧ ∃ u ≤ T, ascendingGOEVandermondeSq (X u ω) = 0} = 0 := by
  let H : Set Ω := {ω | (∀ u ≤ T, ‖X u ω‖ ≤ R) ∧ ∃ u ≤ T, ascendingGOEVandermondeSq (X u ω) = 0}
  let C := max 0 ((2 : ℝ)⁻¹ * Real.log b - L)
  have hC : 0 ≤ C := le_max_left _ _
  have hBound (ε : ℝ) (hε : 0 < ε) : P H ≤ ENNReal.ofReal ε := by
    let a := Real.exp (-(2*C/ε+1))
    have ha : 0 < a := Real.exp_pos _
    have ha₁ : a < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    have hab : a ≤ b := ha₁.le.trans hb
    have hlog : Real.log a = -(2*C/ε+1) := Real.log_exp _
    have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb
    let kappa := (2 : ℝ)⁻¹ * (Real.log b - Real.log a)
    have hkappa : 0 < kappa := mul_pos (by norm_num) (sub_pos.mpr
      (Real.log_lt_log ha (ha₁.trans_le hb)))
    have hkappaε : C ≤ kappa * ε := by
      unfold kappa
      rw [hlog]
      have hEq : (2*C/ε+1)*ε = 2*C+ε := by field_simp
      nlinarith [mul_nonneg hlogb hε.le]
    apply measure_vandermondeCollision_le_of_gridStop hX ha t m ht hStart hEnd hMesh
    filter_upwards [hMean a ⟨ha, ha₁⟩] with k hk
    let Y (ω : Ω) := X (t k (dysonGridStopIndex
      (fun j => X (t k j) ω ∈ dysonLogSafeSet n R a) (m k))) ω
    let E : Set Ω := {ω | ascendingGOEVandermondeSq (Y ω) < a}
    have hA := mul_measureReal_vandermonde_lt_le_clippedLogDeficit P (hMeas a ⟨ha, ha₁⟩ k) ha hab
    have hSmall : kappa * P.real E ≤ C := by
      change kappa * P.real E ≤ (2 : ℝ)⁻¹ * Real.log b -
          ∫ ω, clippedDysonLogVandermonde (a/2) b (ascendingGOEEigenvalue (Y ω)) ∂P at hA
      exact hA.trans ((sub_le_sub_left hk _).trans (le_max_right _ _))
    have hReal : P.real E ≤ ε := le_of_mul_le_mul_left (hSmall.trans hkappaε) hkappa
    change P E ≤ ENNReal.ofReal ε
    rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
    exact ENNReal.ofReal_le_ofReal hReal
  change P H = 0
  by_contra hn
  have hp : 0 < P.real H := ENNReal.toReal_pos hn (measure_ne_top P H)
  have hb := hBound (P.real H/2) (half_pos hp)
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (half_pos hp).le] at hReal
  change P.real H ≤ P.real H/2 at hReal
  linarith

end LevyProbe
