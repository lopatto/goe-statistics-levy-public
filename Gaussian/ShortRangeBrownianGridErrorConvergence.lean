module

public import Gaussian.ShortRangeItoQuadraticError
public import Gaussian.ShortRangeItoCubicError
public import Gaussian.ShortRangeItoCrossError

/-! The quadratic, cubic and mixed stochastic residuals vanish on a fine mesh. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace LevyProbe

private theorem tendsto_zero_of_grid_majorant {F : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ k, 0 ≤ F k)
    (hG : ∀ ε > 0, ∃ G : ℕ → ℝ, Tendsto G atTop (𝓝 (C*ε)) ∧ ∀ k, F k ≤ G k) :
    Tendsto F atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let u := ε/(C+1)
  have hDen : 0 < C+1 := by positivity
  have hu : 0 < u := div_pos hε hDen
  have hCu : C*u < ε := by
    dsimp [u]
    rw [← mul_div_assoc, div_lt_iff₀ hDen]
    linarith only [hε]
  obtain ⟨G,hGt,hFle⟩ := hG u hu
  filter_upwards [hGt.eventually_lt_const hCu] with k hk
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hF k)] using (hFle k).trans_lt hk

/-- `universalityperturbation2`: the three Brownian residual sums in a deterministic
weighted-energy expansion vanish in expectation, uniformly over added variation
increments bounded by a fixed constant times the local step. -/
theorem tendsto_integral_sum_shortRangeBrownianGridErrors {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {a b : ℝ≥0} (hab : a ≤ b) (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ)
    (ht : ∀ k, Monotone (t k)) (hLeft : ∀ k, t k 0 = a) (hRight : ∀ k, t k (m k) = b)
    {μ : ℕ → ℝ} (hμ : Tendsto μ atTop (𝓝 0))
    (hMesh : ∀ k j, j < m k → ((t k (j+1) : ℝ) - t k j) ≤ μ k)
    (A : ℕ → ℕ → Ω → ℝ) (hA : ∀ k j, j < m k → AEMeasurable (A k j) P)
    {K σ : ℝ} (hK : 0 ≤ K)
    (hDrift : ∀ k j, j < m k → ∀ᵐ ω ∂P, |A k j ω| ≤ K*((t k (j+1) : ℝ)-t k j)) :
    let D (k j : ℕ) (ω : Ω) := σ*(B (t k (j+1)) ω - B (t k j) ω)
    let h (k j : ℕ) := (t k (j+1) : ℝ)-t k j
    Tendsto (fun k => ∫ ω, ∑ j ∈ Finset.range (m k),
      |(D k j ω + A k j ω)^2 - (D k j ω)^2| ∂P) atTop (𝓝 0) ∧
    Tendsto (fun k => ∫ ω, ∑ j ∈ Finset.range (m k), |D k j ω + A k j ω|^3 ∂P) atTop (𝓝 0) ∧
    Tendsto (fun k => ∫ ω, ∑ j ∈ Finset.range (m k), h k j*|D k j ω + A k j ω| ∂P) atTop (𝓝 0) := by
  intro D h
  let T := (b : ℝ)-a
  have hT : 0 ≤ T := sub_nonneg.mpr (by exact_mod_cast hab)
  have hh (k j : ℕ) : 0 ≤ h k j := sub_nonneg.mpr (by exact_mod_cast ht k (Nat.le_succ j))
  constructor
  · apply tendsto_zero_of_grid_majorant (C := σ^2*T) (by positivity)
    · intro k
      exact integral_nonneg fun ω => Finset.sum_nonneg fun j _ => abs_nonneg _
    · intro ε hε
      let G (u : ℝ) := (ε*σ^2 + (1+ε⁻¹)*K^2*u)*T
      have hGc : Continuous G := by dsimp [G]; fun_prop
      refine ⟨fun k => G (μ k), ?_, fun k => ?_⟩
      · have hL := (hGc.continuousAt (x := 0)).tendsto.comp hμ
        have hG0 : G 0 = σ^2*T*ε := by
          simp only [G,mul_zero,add_zero]
          ring
        simpa only [Function.comp_def,hG0] using hL
      · simpa only [D,G,T,hRight k,hLeft k] using
          integral_sum_shortRange_quadraticError_le hB (ht k) (m k) (A k) (hA k) hε (hDrift k) (hMesh k)
  constructor
  · apply tendsto_zero_of_grid_majorant (C := 4*σ^2*T) (by positivity)
    · intro k
      exact integral_nonneg fun ω => Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) _
    · intro ε hε
      let G (u : ℝ) := (4*ε*σ^2 + 3*σ^4*u/ε + 4*K^3*u^2)*T
      have hGc : Continuous G := by dsimp [G]; fun_prop
      refine ⟨fun k => G (μ k), ?_, fun k => ?_⟩
      · have hL := (hGc.continuousAt (x := 0)).tendsto.comp hμ
        have hG0 : G 0 = 4*σ^2*T*ε := by
          simp only [G,mul_zero,zero_div,add_zero,zero_pow (by decide : 2≠0)]
          ring
        simpa only [Function.comp_def,hG0] using hL
      · simpa only [D,G,T,hRight k,hLeft k] using
          integral_sum_shortRange_absCube_le hB (ht k) (m k) (A k) (hA k) hK hε (hDrift k) (hMesh k)
  · apply tendsto_zero_of_grid_majorant (C := σ^2*T) (by positivity)
    · intro k
      exact integral_nonneg fun ω => Finset.sum_nonneg fun j _ => mul_nonneg (hh k j) (abs_nonneg _)
    · intro ε hε
      let G (u : ℝ) := (ε*σ^2 + (K+(4*ε)⁻¹)*u)*T
      have hGc : Continuous G := by dsimp [G]; fun_prop
      refine ⟨fun k => G (μ k), ?_, fun k => ?_⟩
      · have hL := (hGc.continuousAt (x := 0)).tendsto.comp hμ
        have hG0 : G 0 = σ^2*T*ε := by
          simp only [G,mul_zero,add_zero]
          ring
        simpa only [Function.comp_def,hG0] using hL
      · simpa only [D,h,G,T,hRight k,hLeft k] using
          integral_sum_shortRange_timeMulAbsIncrement_le hB (ht k) (m k) (A k) (hA k) hK hε (hDrift k) (hMesh k)

end LevyProbe
