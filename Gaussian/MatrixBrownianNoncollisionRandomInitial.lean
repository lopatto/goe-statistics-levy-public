module

public import Gaussian.MatrixBrownianNoncollisionFromExpectation
public import Gaussian.MatrixBrownianNoncollisionNormalizedDeficit

/-! Noncollision from convergence of clipped expectations with an a.e. simple random start. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace LevyProbe

/-- For an a.e. positive initial Vandermonde square, late sampled expected stopped logs may
lose a fixed bounded amount relative to the initial clipped expectation. This still rules out
continuous collisions inside the norm cap, since the normalized initial deficit tends to zero. -/
theorem measure_vandermondeCollision_eq_zero_of_randomStartExpectations
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → UpperEntries n} (hX : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hInitialMeas : AEMeasurable (X 0) P)
    (hInitialPos : ∀ᵐ ω ∂P, 0 < ascendingGOEVandermondeSq (X 0 ω))
    {T : ℝ≥0} {R b : ℝ} (hb : 1 ≤ b)
    (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hStart : ∀ k, t k 0 = 0) (hEnd : ∀ k, t k (m k) = T)
    (hMesh : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ k in atTop, ∀ j < m k, t k (j+1) - t k j ≤ δ)
    (hMeas : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ k, AEMeasurable (fun ω =>
      let Good (j : ℕ) := X (t k j) ω ∈ dysonLogSafeSet n R a
      X (t k (dysonGridStopIndex Good (m k))) ω) P)
    (hMean : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ᶠ k in atTop,
      (∫ ω, clippedDysonLogVandermonde (a/2) b (ascendingGOEEigenvalue (X 0 ω)) ∂P) - 1 ≤
        ∫ ω, let Good (j : ℕ) := X (t k j) ω ∈ dysonLogSafeSet n R a
          clippedDysonLogVandermonde (a/2) b
            (ascendingGOEEigenvalue (X (t k (dysonGridStopIndex Good (m k))) ω)) ∂P) :
    P {ω | (∀ u ≤ T, ‖X u ω‖ ≤ R) ∧ ∃ u ≤ T, ascendingGOEVandermondeSq (X u ω) = 0} = 0 := by
  let H : Set Ω := {ω | (∀ u ≤ T, ‖X u ω‖ ≤ R) ∧ ∃ u ≤ T, ascendingGOEVandermondeSq (X u ω) = 0}
  let Q (ω : Ω) := ascendingGOEVandermondeSq (X 0 ω)
  let a (j : ℕ) := Real.exp (-((j : ℝ)+1))
  let G (j : ℕ) (ω : Ω) :=
    (Real.log b - Real.log (max (a j/2) (min b (Q ω)))) / ((j : ℝ)+1)
  have hQ : AEMeasurable Q P := (continuous_ascendingGOEVandermondeSq n).measurable.comp_aemeasurable hInitialMeas
  have hG : Tendsto (fun j => ∫ ω, G j ω ∂P) atTop (𝓝 0) :=
    tendsto_integral_normalized_clip_deficit_of_ae_pos hQ hInitialPos hb
  have hZero : Tendsto (fun j : ℕ => 2 / ((j : ℝ)+1)) atTop (𝓝 0) := by
    simpa only [one_div, ← div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hTail : Tendsto (fun j : ℕ => (∫ ω, G j ω ∂P) + 2 / ((j : ℝ)+1)) atTop (𝓝 0) := by
    simpa only [add_zero] using hG.add hZero
  have hSmall (ε : ℝ) (hε : 0 < ε) : P H ≤ ENNReal.ofReal ε := by
    obtain ⟨j, hj⟩ := (hTail.eventually_lt_const hε).exists
    have ha₀ : 0 < a j := Real.exp_pos _
    have ha₁ : a j < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.mpr (by positivity))
    have hab : a j ≤ b := ha₁.le.trans hb
    have ha : a j ∈ Ioo (0 : ℝ) 1 := ⟨ha₀, ha₁⟩
    let F (ω : Ω) := clippedDysonLogVandermonde (a j/2) b (ascendingGOEEigenvalue (X 0 ω))
    let U := (2 : ℝ)⁻¹ * Real.log b
    let r := (2 : ℝ)⁻¹ * ((j : ℝ)+1)
    have hr : 0 < r := by unfold r; positivity
    have hFI : Integrable F P := by
      let lo := (2 : ℝ)⁻¹ * Real.log (a j/2)
      have hF : AEMeasurable F P := ((continuous_clippedDysonLogVandermonde (half_pos ha₀)).comp
        (continuous_ascendingGOEEigenvalues n)).measurable.comp_aemeasurable hInitialMeas
      refine Integrable.of_bound hF.aestronglyMeasurable (|lo|+|U|) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hz : lo ≤ F ω ∧ F ω ≤ U := clippedDysonLogVandermonde_bounds (half_pos ha₀)
        ((by linarith : a j/2 ≤ a j).trans hab) _
      exact ⟨((neg_le_neg (le_add_of_nonneg_right (abs_nonneg U))).trans (neg_abs_le lo)).trans hz.1,
        hz.2.trans ((le_abs_self U).trans (le_add_of_nonneg_left (abs_nonneg lo)))⟩
    have hIdentity : U - (∫ ω, F ω ∂P) + 1 = r * ((∫ ω, G j ω ∂P) + 2 / ((j : ℝ)+1)) := by
      have hExpr (ω : Ω) : G j ω = (Real.log b - 2 * F ω) / ((j : ℝ)+1) := by
        unfold G F Q ascendingGOEVandermondeSq clippedDysonLogVandermonde
        ring
      simp_rw [hExpr]
      rw [integral_div, integral_sub (integrable_const (Real.log b)) (hFI.const_mul 2),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      unfold r U
      field_simp [show (j : ℝ)+1 ≠ 0 by positivity]
      <;> ring
    have hrκ : r ≤ (2 : ℝ)⁻¹ * (Real.log b - Real.log (a j)) := by
      have hLog : Real.log (a j) = -((j : ℝ)+1) := Real.log_exp _
      rw [hLog]
      unfold r
      linarith [Real.log_nonneg hb]
    apply measure_vandermondeCollision_le_of_gridStop hX ha₀ t m ht hStart hEnd hMesh
    filter_upwards [hMean (a j) ha] with k hk
    let Y (ω : Ω) := X (t k (dysonGridStopIndex
      (fun i => X (t k i) ω ∈ dysonLogSafeSet n R (a j)) (m k))) ω
    let E : Set Ω := {ω | ascendingGOEVandermondeSq (Y ω) < a j}
    have hDef := mul_measureReal_vandermonde_lt_le_clippedLogDeficit P (hMeas (a j) ha k) ha₀ hab
    have hE : r * P.real E ≤ r * ε := by
      calc
        _ ≤ ((2 : ℝ)⁻¹ * (Real.log b - Real.log (a j))) * P.real E :=
          mul_le_mul_of_nonneg_right hrκ measureReal_nonneg
        _ ≤ U - ∫ ω, clippedDysonLogVandermonde (a j/2) b (ascendingGOEEigenvalue (Y ω)) ∂P := hDef
        _ ≤ U - (∫ ω, F ω ∂P) + 1 := by
          change (∫ ω, F ω ∂P) - 1 ≤
            ∫ ω, clippedDysonLogVandermonde (a j/2) b (ascendingGOEEigenvalue (Y ω)) ∂P at hk
          linarith
        _ ≤ _ := hIdentity.le.trans (mul_le_mul_of_nonneg_left hj.le hr.le)
    have hReal := le_of_mul_le_mul_left hE hr
    change P E ≤ ENNReal.ofReal ε
    rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
    exact ENNReal.ofReal_le_ofReal hReal
  change P H = 0
  by_contra hn
  have hp : 0 < P.real H := ENNReal.toReal_pos hn (measure_ne_top P H)
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hSmall (P.real H/2) (half_pos hp))
  rw [ENNReal.toReal_ofReal (half_pos hp).le] at hReal
  change P.real H ≤ P.real H/2 at hReal
  linarith

end LevyProbe
