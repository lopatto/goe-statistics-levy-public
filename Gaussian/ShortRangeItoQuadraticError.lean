module

public import Gaussian.ShortRangeItoElementary

/-! Expected quadratic error when replacing finite-variation coordinate increments by noise. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: on a bounded-drift grid, replacing the squared coordinate
increments by squared Brownian increments contributes a vanishing error in expectation.
The mesh width and the free positive Young parameter appear explicitly. -/
theorem integral_sum_shortRange_quadraticError_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {t : ℕ → ℝ≥0} (ht : Monotone t)
    (m : ℕ) (A : ℕ → Ω → ℝ) (hA : ∀ j < m, AEMeasurable (A j) P)
    {K σ M δ : ℝ} (hδ : 0 < δ)
    (hDrift : ∀ j < m, ∀ᵐ ω ∂P, |A j ω| ≤ K * ((t (j+1) : ℝ) - t j))
    (hMesh : ∀ j < m, ((t (j+1) : ℝ) - t j) ≤ M) :
    let D (j : ℕ) (ω : Ω) := σ * (B (t (j+1)) ω - B (t j) ω)
    (∫ ω, ∑ j ∈ Finset.range m, |(D j ω + A j ω)^2 - (D j ω)^2| ∂P) ≤
      (δ * σ^2 + (1 + δ⁻¹) * K^2 * M) * ((t m : ℝ) - t 0) := by
  intro D
  let _ : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let d (j : ℕ) := (t (j+1) : ℝ) - t j
  let R (j : ℕ) (ω : Ω) := |(D j ω + A j ω)^2 - (D j ω)^2|
  let S (j : ℕ) (ω : Ω) := δ * (D j ω)^2 + ((1 + δ⁻¹) * K^2 * M) * d j
  have hDMeas (j : ℕ) : AEMeasurable (D j) P :=
    aemeasurable_const.mul ((hB.aemeasurable _).sub (hB.aemeasurable _))
  have hDInt (j : ℕ) : Integrable (fun ω => (D j ω)^2) P := by
    simpa only [D, mul_pow] using (hB.integrable_pow_sub (t j) (t (j+1)) 2).const_mul (σ^2)
  have hDExp (j : ℕ) : (∫ ω, (D j ω)^2 ∂P) = σ^2 * d j := by
    simp only [D, d, mul_pow, integral_const_mul]
    rw [hB.integral_sq_sub_of_le (ht (Nat.le_succ j))]
  have hRMeas (j : ℕ) (hj : j < m) : AEStronglyMeasurable (R j) P :=
    by
      have h := ((((hDMeas j).add (hA j hj)).pow_const 2).sub ((hDMeas j).pow_const 2))
      simpa only [R, Real.norm_eq_abs, Pi.add_apply, Pi.sub_apply, Pi.pow_apply] using h.aestronglyMeasurable.norm
  have hSInt (j : ℕ) : Integrable (S j) P := (hDInt j).const_mul δ |>.add (integrable_const _)
  have hLe (j : ℕ) (hj : j < m) : R j ≤ᵐ[P] S j := by
    have hd : 0 ≤ d j := sub_nonneg.mpr (by exact_mod_cast ht (Nat.le_succ j))
    have hδinv : 0 ≤ 1 + δ⁻¹ := by positivity
    filter_upwards [hDrift j hj] with ω hω
    have hDriftSq : (A j ω)^2 ≤ K^2 * (d j)^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hω 2
      simpa only [sq_abs, mul_pow] using h
    have hMeshSq : K^2 * (d j)^2 ≤ K^2 * M * d j := by
      have h := mul_le_mul_of_nonneg_right (hMesh j hj) hd
      calc
        _ = K^2 * (d j * d j) := by ring
        _ ≤ K^2 * (M * d j) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ δ * (D j ω)^2 + (1 + δ⁻¹) * (A j ω)^2 := shortRange_abs_sq_add_sub_sq_le _ _ _ hδ
      _ ≤ δ * (D j ω)^2 + (1 + δ⁻¹) * (K^2 * M * d j) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hDriftSq.trans hMeshSq) hδinv)
      _ = S j ω := by dsimp [S]; ring
  have hRInt (j : ℕ) (hj : j < m) : Integrable (R j) P := (hSInt j).mono' (hRMeas j hj)
    ((hLe j hj).mono (fun ω h => by simpa only [R, Real.norm_eq_abs, abs_abs] using h))
  have hSExp (j : ℕ) : (∫ ω, S j ω ∂P) = (δ * σ^2 + (1 + δ⁻¹) * K^2 * M) * d j := by
    have h1 : Integrable (fun ω => δ * (D j ω)^2) P := (hDInt j).const_mul δ
    change (∫ ω, δ * (D j ω)^2 + ((1 + δ⁻¹) * K^2 * M) * d j ∂P) = _
    rw [integral_add h1 (integrable_const _), integral_const_mul, hDExp j, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  change (∫ ω, ∑ j ∈ Finset.range m, R j ω ∂P) ≤ _
  rw [integral_finsetSum _ (fun j hj => hRInt j (Finset.mem_range.mp hj))]
  calc
    _ ≤ ∑ j ∈ Finset.range m, ∫ ω, S j ω ∂P := Finset.sum_le_sum fun j hj =>
      integral_mono_ae (hRInt j (Finset.mem_range.mp hj)) (hSInt j) (hLe j (Finset.mem_range.mp hj))
    _ = _ := by
      simp only [hSExp, ← Finset.mul_sum, d]
      rw [Finset.sum_range_sub (fun j => (t j : ℝ)) m]

end LevyProbe
