module

public import Gaussian.ShortRangeWeightedGridMoments
public import Gaussian.ShortRangeBrownianGridErrorConvergence

/-! Combining all six weighted-energy mesh residuals. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace LevyProbe

/-- `universalityperturbation2`: bounded finite variation increments and convergent left
rectangle approximations make the total scalar weighted-energy residual converge to zero
in expectation on any fixed interval and deterministic vanishing mesh. -/
theorem tendsto_integral_sum_shortRangeWeightedStepResidual {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {s T : ℝ≥0} (hst : s ≤ T) (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ)
    (ht : ∀ k, Monotone (t k)) (hLeft : ∀ k, t k 0 = s) (hRight : ∀ k, t k (m k) = T)
    {μ : ℕ → ℝ} (hμ : Tendsto μ atTop (𝓝 0))
    (hMesh : ∀ k j, j < m k → ((t k (j+1) : ℝ) - t k j) ≤ μ k)
    (V v A a : ℕ → ℕ → Ω → ℝ) (hV : ∀ k j, j < m k → Integrable (V k j) P)
    (hv : ∀ k j, j < m k → Integrable (v k j) P) (ha : ∀ k j, j < m k → Integrable (a k j) P)
    (hA : ∀ k j, j < m k → AEMeasurable (A k j) P) {K σ : ℝ} (hK : 0 ≤ K)
    (hDrift : ∀ k j, j < m k → ∀ᵐ ω ∂P, |A k j ω| ≤ K*((t k (j+1) : ℝ)-t k j)) :
    let h (k j : ℕ) := (t k (j+1) : ℝ)-t k j
    let D (k j : ℕ) (ω : Ω) := σ*(B (t k (j+1)) ω - B (t k j) ω)
    Tendsto (fun k => ∫ ω, ∑ j ∈ Finset.range (m k), |V k j ω-v k j ω*h k j| ∂P) atTop (𝓝 0) →
    Tendsto (fun k => ∫ ω, ∑ j ∈ Finset.range (m k), |A k j ω-a k j ω*h k j| ∂P) atTop (𝓝 0) →
    Tendsto (fun k => ∫ ω, ∑ j ∈ Finset.range (m k),
      shortRangeWeightedStepResidual (h k j) (V k j ω) (v k j ω) (D k j ω) (A k j ω) (a k j ω) ∂P)
      atTop (𝓝 0) := by
  intro h D hVLim hALim
  let _ : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let R₁ (k j : ℕ) (ω : Ω) := |V k j ω-v k j ω*h k j|
  let R₂ (k j : ℕ) (_ : Ω) := (h k j)^2
  let Y (k j : ℕ) (ω : Ω) := D k j ω + A k j ω
  let R₃ (k j : ℕ) (ω : Ω) := |Y k j ω|^3
  let R₄ (k j : ℕ) (ω : Ω) := h k j * |Y k j ω|
  let R₅ (k j : ℕ) (ω : Ω) := |A k j ω-a k j ω*h k j|
  let R₆ (k j : ℕ) (ω : Ω) := |(Y k j ω)^2-(D k j ω)^2|
  have hh (k j : ℕ) : 0 ≤ h k j := sub_nonneg.mpr (by exact_mod_cast ht k (Nat.le_succ j))
  have hD (k j : ℕ) : Integrable (fun ω => (D k j ω)^2) P := by
    simpa only [D,mul_pow] using (hB.integrable_pow_sub (t k j) (t k (j+1)) 2).const_mul (σ^2)
  have hYLp (k j : ℕ) (hj : j < m k) (p : ℕ) : MemLp (Y k j) p P :=
    memLp_shortRange_boundedDriftIncrement hB (ht k (Nat.le_succ j)) σ (A k j)
      (hA k j hj) (hDrift k j hj) p
  have hAInt (k j : ℕ) (hj : j < m k) : Integrable (A k j) P :=
    Integrable.of_bound (hA k j hj).aestronglyMeasurable (K*h k j)
      (by simpa only [Real.norm_eq_abs] using hDrift k j hj)
  have hR₁ (k j : ℕ) (hj : j < m k) : Integrable (R₁ k j) P := by
    simpa only [R₁, Real.norm_eq_abs, Pi.sub_apply] using
      ((hV k j hj).sub ((hv k j hj).mul_const (h k j))).norm
  have hR₂ (k j : ℕ) : Integrable (R₂ k j) P := integrable_const _
  have hR₃ (k j : ℕ) (hj : j < m k) : Integrable (R₃ k j) P := by
    simpa only [R₃,Real.norm_eq_abs] using (hYLp k j hj 3).integrable_norm_pow (by decide)
  have hR₄ (k j : ℕ) (hj : j < m k) : Integrable (R₄ k j) P := by
    simpa only [R₄,Real.norm_eq_abs] using ((hYLp k j hj 2).integrable (by norm_num)).norm.const_mul (h k j)
  have hR₅ (k j : ℕ) (hj : j < m k) : Integrable (R₅ k j) P := by
    simpa only [R₅,Real.norm_eq_abs,Pi.sub_apply] using
      ((hAInt k j hj).sub ((ha k j hj).mul_const (h k j))).norm
  have hR₆ (k j : ℕ) (hj : j < m k) : Integrable (R₆ k j) P := by
    simpa only [R₆,Real.norm_eq_abs,Pi.sub_apply] using ((hYLp k j hj 2).integrable_sq.sub (hD k j)).norm
  let J (k : ℕ) (f : ℕ → ℕ → Ω → ℝ) (ω : Ω) := ∑ j ∈ Finset.range (m k), f k j ω
  have hJI (k : ℕ) {f : ℕ → ℕ → Ω → ℝ} (hf : ∀ j < m k, Integrable (f k j) P) :
      Integrable (J k f) P := integrable_finsetSum _ fun j hj => hf j (Finset.mem_range.mp hj)
  have h₂lim : Tendsto (fun k => ∫ ω, J k R₂ ω ∂P) atTop (𝓝 0) := by
    have hLo (k : ℕ) : 0 ≤ ∫ ω, J k R₂ ω ∂P :=
      integral_nonneg fun ω => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hUp (k : ℕ) : (∫ ω, J k R₂ ω ∂P) ≤ μ k*((T : ℝ)-s) := by
      simp only [J,R₂,integral_const,probReal_univ,one_smul]
      calc
        _ ≤ ∑ j ∈ Finset.range (m k), μ k*h k j := Finset.sum_le_sum fun j hj => by
          simpa only [pow_two] using mul_le_mul_of_nonneg_right (hMesh k j (Finset.mem_range.mp hj)) (hh k j)
        _ = _ := by
          rw [← Finset.mul_sum]
          dsimp only [h]
          rw [Finset.sum_range_sub (fun j => (t k j : ℝ)) (m k), hLeft k,hRight k]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hLo hUp
    simpa only [zero_mul] using hμ.mul_const ((T : ℝ)-s)
  have ⟨h₆lim,h₃lim,h₄lim⟩ := tendsto_integral_sum_shortRangeBrownianGridErrors
    hB hst t m ht hLeft hRight hμ hMesh A hA (σ := σ) hK hDrift
  have hlim := ((((hVLim.add h₂lim).add h₃lim).add h₄lim).add hALim).add h₆lim
  have hEq (k : ℕ) : (∫ ω, ∑ j ∈ Finset.range (m k), shortRangeWeightedStepResidual (h k j)
      (V k j ω) (v k j ω) (D k j ω) (A k j ω) (a k j ω) ∂P) =
      (∫ ω, J k R₁ ω ∂P) + (∫ ω, J k R₂ ω ∂P) + (∫ ω, J k R₃ ω ∂P) +
      (∫ ω, J k R₄ ω ∂P) + (∫ ω, J k R₅ ω ∂P) + ∫ ω, J k R₆ ω ∂P := by
    simp only [shortRangeWeightedStepResidual,Finset.sum_add_distrib]
    change (∫ ω, J k R₁ ω + J k R₂ ω + J k R₃ ω + J k R₄ ω + J k R₅ ω + J k R₆ ω ∂P) = _
    have i₁ : Integrable (J k R₁) P := hJI k (hR₁ k)
    have i₂ : Integrable (J k R₂) P := hJI k (fun j _ => hR₂ k j)
    have i₃ : Integrable (J k R₃) P := hJI k (hR₃ k)
    have i₄ : Integrable (J k R₄) P := hJI k (hR₄ k)
    have i₅ : Integrable (J k R₅) P := hJI k (hR₅ k)
    have i₆ : Integrable (J k R₆) P := hJI k (hR₆ k)
    have a₂ : Integrable (fun ω => J k R₁ ω + J k R₂ ω) P := i₁.add i₂
    have a₃ : Integrable (fun ω => J k R₁ ω + J k R₂ ω + J k R₃ ω) P := a₂.add i₃
    have a₄ : Integrable (fun ω => J k R₁ ω + J k R₂ ω + J k R₃ ω + J k R₄ ω) P := a₃.add i₄
    have a₅ : Integrable (fun ω => J k R₁ ω + J k R₂ ω + J k R₃ ω + J k R₄ ω + J k R₅ ω) P := a₄.add i₅
    rw [integral_add a₅ i₆, integral_add a₄ i₅, integral_add a₃ i₄, integral_add a₂ i₃,
      integral_add i₁ i₂]
  simp_rw [hEq]
  simpa only [add_zero,J,R₁,R₃,R₄,R₅,R₆,Y] using hlim

end LevyProbe
