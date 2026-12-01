module

public import TauCeti.Probability.BrownianMotion.Filtered
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Third-order Taylor error on short-range Brownian meshes with bounded drift. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators NNReal

namespace LevyProbe

private theorem cube_add_le_four {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y)^3 ≤ 4 * (x^3 + y^3) := by
  have h : 0 ≤ 3 * (x+y) * (x-y)^2 := by positivity
  calc
    _ ≤ (x+y)^3 + 3 * (x+y) * (x-y)^2 := le_add_of_nonneg_right h
    _ = _ := by ring

private theorem cube_le_second_fourth (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |x|^3 ≤ ε*x^2 + x^4/(4*ε) := by
  have h : 0 ≤ |x|^2 * (|x|-2*ε)^2 / (4*ε) := by positivity
  calc
    _ ≤ |x|^3 + |x|^2 * (|x|-2*ε)^2 / (4*ε) := le_add_of_nonneg_right h
    _ = ε*|x|^2 + (|x|^2)^2/(4*ε) := by
      field_simp [hε.ne']
      ring
    _ = _ := by rw [sq_abs, ← pow_mul]

/-- `universalityperturbation2`: the third-order error budget for a scalar Brownian
coordinate with a bounded drift tends to zero with the deterministic mesh. The free
Taylor-error parameter is chosen before the mesh width. -/
theorem integral_sum_shortRange_absCube_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {t : ℕ → ℝ≥0} (ht : Monotone t)
    (m : ℕ) (A : ℕ → Ω → ℝ) (hA : ∀ j < m, AEMeasurable (A j) P)
    {K σ M ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (hDrift : ∀ j < m, ∀ᵐ ω ∂P, |A j ω| ≤ K * ((t (j+1) : ℝ) - t j))
    (hMesh : ∀ j < m, ((t (j+1) : ℝ) - t j) ≤ M) :
    let D (j : ℕ) (ω : Ω) := σ * (B (t (j+1)) ω - B (t j) ω)
    (∫ ω, ∑ j ∈ Finset.range m, |D j ω + A j ω|^3 ∂P) ≤
      (4 * ε * σ^2 + 3 * σ^4 * M / ε + 4 * K^3 * M^2) * ((t m : ℝ) - t 0) := by
  intro D
  let _ : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let d (j : ℕ) := (t (j+1) : ℝ) - t j
  let R (j : ℕ) (ω : Ω) := |D j ω + A j ω|^3
  let S (j : ℕ) (ω : Ω) := 4 * ε * (D j ω)^2 + ε⁻¹ * (D j ω)^4 + 4 * K^3 * M^2 * d j
  have hDMeas (j : ℕ) : AEMeasurable (D j) P :=
    aemeasurable_const.mul ((hB.aemeasurable _).sub (hB.aemeasurable _))
  have hDInt (j p : ℕ) : Integrable (fun ω => (D j ω)^p) P := by
    simpa only [D, mul_pow] using (hB.integrable_pow_sub (t j) (t (j+1)) p).const_mul (σ^p)
  have hD₂ (j : ℕ) : (∫ ω, (D j ω)^2 ∂P) = σ^2 * d j := by
    simp only [D, d, mul_pow, integral_const_mul]
    rw [hB.integral_sq_sub_of_le (ht (Nat.le_succ j))]
  have hD₄ (j : ℕ) : (∫ ω, (D j ω)^4 ∂P) = 3 * σ^4 * (d j)^2 := by
    simp only [D, d, mul_pow, integral_const_mul]
    rw [hB.integral_pow_four_sub_of_le (ht (Nat.le_succ j))]
    ring
  have hRMeas (j : ℕ) (hj : j < m) : AEStronglyMeasurable (R j) P := by
    have hSum : AEMeasurable (fun ω => D j ω + A j ω) P := (hDMeas j).add (hA j hj)
    have hAbs : AEMeasurable (fun ω => |D j ω + A j ω|) P :=
      (continuous_abs.measurable.comp_aemeasurable hSum)
    exact (hAbs.pow_const (3 : ℕ)).aestronglyMeasurable
  have hS₁ (j : ℕ) : Integrable (fun ω => 4 * ε * (D j ω)^2 + ε⁻¹ * (D j ω)^4) P :=
    ((hDInt j 2).const_mul (4 * ε)).add ((hDInt j 4).const_mul ε⁻¹)
  have hSInt (j : ℕ) : Integrable (S j) P := (hS₁ j).add (integrable_const _)
  have hd (j : ℕ) : 0 ≤ d j := sub_nonneg.mpr (by exact_mod_cast ht (Nat.le_succ j))
  have hDSq (j : ℕ) (hj : j < m) : (d j)^2 ≤ M * d j := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hMesh j hj) (hd j)
  have hDCu (j : ℕ) (hj : j < m) : (d j)^3 ≤ M^2 * d j := by
    have hf := pow_le_pow_left₀ (hd j) (hMesh j hj) 2
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hf (hd j)
  have hLe (j : ℕ) (hj : j < m) : R j ≤ᵐ[P] S j := by
    filter_upwards [hDrift j hj] with ω hω
    have hDriftCub : |A j ω|^3 ≤ K^3 * (M^2 * d j) := calc
      _ ≤ (K * d j)^3 := pow_le_pow_left₀ (abs_nonneg _) hω 3
      _ = K^3 * (d j)^3 := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hDCu j hj) (by positivity)
    calc
      _ ≤ (|D j ω| + |A j ω|)^3 := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 3
      _ ≤ 4 * (|D j ω|^3 + |A j ω|^3) := cube_add_le_four (abs_nonneg _) (abs_nonneg _)
      _ ≤ 4 * (ε*(D j ω)^2 + (D j ω)^4/(4*ε) + K^3 * (M^2 * d j)) :=
        mul_le_mul_of_nonneg_left (add_le_add (cube_le_second_fourth _ hε) hDriftCub) (by norm_num)
      _ = S j ω := by
        dsimp [S]
        field_simp [hε.ne']
  have hRInt (j : ℕ) (hj : j < m) : Integrable (R j) P := (hSInt j).mono' (hRMeas j hj)
    ((hLe j hj).mono (fun ω h => by simp only [R, Real.norm_eq_abs, abs_pow, abs_abs] at h ⊢; exact h))
  let C := 4 * ε * σ^2 + 3 * σ^4 * M / ε + 4 * K^3 * M^2
  have hSExp (j : ℕ) (hj : j < m) : (∫ ω, S j ω ∂P) ≤ C * d j := by
    change (∫ ω, 4 * ε * (D j ω)^2 + ε⁻¹ * (D j ω)^4 + 4 * K^3 * M^2 * d j ∂P) ≤ _
    rw [integral_add (hS₁ j) (integrable_const _), integral_add ((hDInt j 2).const_mul (4 * ε))
      ((hDInt j 4).const_mul ε⁻¹), integral_const_mul, integral_const_mul, hD₂ j, hD₄ j,
      integral_const, probReal_univ, one_smul]
    calc
      _ ≤ 4 * ε * (σ^2 * d j) + ε⁻¹ * (3 * σ^4 * (M * d j)) + 4 * K^3 * M^2 * d j := by
        have h := mul_le_mul_of_nonneg_left (hDSq j hj) (show 0 ≤ 3 * σ^4 by positivity)
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))) le_rfl
      _ = C * d j := by dsimp [C]; ring
  change (∫ ω, ∑ j ∈ Finset.range m, R j ω ∂P) ≤ _
  rw [integral_finsetSum _ (fun j hj => hRInt j (Finset.mem_range.mp hj))]
  calc
    _ ≤ ∑ j ∈ Finset.range m, C * d j := Finset.sum_le_sum fun j hj =>
      (integral_mono_ae (hRInt j (Finset.mem_range.mp hj)) (hSInt j) (hLe j (Finset.mem_range.mp hj))).trans
        (hSExp j (Finset.mem_range.mp hj))
    _ = _ := by
      rw [← Finset.mul_sum]
      dsimp only [d, C]
      rw [Finset.sum_range_sub (fun j => (t j : ℝ)) m]

end LevyProbe
