module

public import TauCeti.Probability.BrownianMotion.Filtered
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mixed Brownian and finite variation errors in the weighted energy expansion. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators NNReal

namespace LevyProbe

private theorem shortRange_crossYoung {a h : ℝ} {ε : ℝ} (hε : 0 < ε) :
    h * |a| ≤ ε * a^2 + h^2/(4*ε) := by
  have hs := sq_nonneg (2 * ε * |a| - h)
  have hEq : (2 * ε * |a| - h)^2 = 4*ε * (ε*a^2 - h*|a|) + h^2 := by
    rw [← sq_abs a]
    ring
  rw [hEq] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 4 * ε by positivity)
  rw [mul_add, show 4*ε*(h^2/(4*ε)) = h^2 by field_simp [hε.ne']]
  linarith only [hs]

/-- `universalityperturbation2`: a finite variation factor times a Brownian coordinate
increment makes a vanishing contribution on deterministic grids of vanishing width.
A bounded drift in the Brownian coordinate is included. -/
theorem integral_sum_shortRange_timeMulAbsIncrement_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {t : ℕ → ℝ≥0} (ht : Monotone t)
    (m : ℕ) (A : ℕ → Ω → ℝ) (hA : ∀ j < m, AEMeasurable (A j) P)
    {K σ M ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (hDrift : ∀ j < m, ∀ᵐ ω ∂P, |A j ω| ≤ K * ((t (j+1) : ℝ) - t j))
    (hMesh : ∀ j < m, ((t (j+1) : ℝ) - t j) ≤ M) :
    let D (j : ℕ) (ω : Ω) := σ * (B (t (j+1)) ω - B (t j) ω)
    let d (j : ℕ) := (t (j+1) : ℝ) - t j
    (∫ ω, ∑ j ∈ Finset.range m, d j * |D j ω + A j ω| ∂P) ≤
      (ε * σ^2 + (K + (4*ε)⁻¹)*M) * ((t m : ℝ) - t 0) := by
  intro D d
  let _ : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let R (j : ℕ) (ω : Ω) := d j * |D j ω + A j ω|
  let S (j : ℕ) (ω : Ω) := ε * (D j ω)^2 + (K + (4*ε)⁻¹)*M*d j
  have hDMeas (j : ℕ) : AEMeasurable (D j) P :=
    aemeasurable_const.mul ((hB.aemeasurable _).sub (hB.aemeasurable _))
  have hDInt (j : ℕ) : Integrable (fun ω => (D j ω)^2) P := by
    simpa only [D, mul_pow] using (hB.integrable_pow_sub (t j) (t (j+1)) 2).const_mul (σ^2)
  have hDExp (j : ℕ) : (∫ ω, (D j ω)^2 ∂P) = σ^2 * d j := by
    simp only [D, d, mul_pow, integral_const_mul]
    rw [hB.integral_sq_sub_of_le (ht (Nat.le_succ j))]
  have hRMeas (j : ℕ) (hj : j < m) : AEStronglyMeasurable (R j) P := by
    have hSum : AEMeasurable (fun ω => D j ω + A j ω) P := (hDMeas j).add (hA j hj)
    have hAbs := continuous_abs.measurable.comp_aemeasurable hSum
    exact (aemeasurable_const.mul hAbs).aestronglyMeasurable
  have hSInt (j : ℕ) : Integrable (S j) P := (hDInt j).const_mul ε |>.add (integrable_const _)
  have hd (j : ℕ) : 0 ≤ d j := sub_nonneg.mpr (by exact_mod_cast ht (Nat.le_succ j))
  have hC : 0 ≤ K + (4*ε)⁻¹ := by positivity
  have hLe (j : ℕ) (hj : j < m) : R j ≤ᵐ[P] S j := by
    filter_upwards [hDrift j hj] with ω hω
    calc
      _ ≤ d j*(|D j ω|+|A j ω|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (hd j)
      _ ≤ d j*|D j ω| + K*(d j)^2 := by
        rw [mul_add]
        exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hω (hd j)).trans_eq (by ring))
      _ ≤ ε*(D j ω)^2 + (d j)^2/(4*ε) + K*(d j)^2 :=
        add_le_add (shortRange_crossYoung hε) le_rfl
      _ = ε*(D j ω)^2 + (K + (4*ε)⁻¹)*(d j)^2 := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (hMesh j hj) (hd j)
        have hSq : (d j)^2 ≤ M*d j := by simpa only [pow_two] using h
        exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSq hC)).trans_eq (by dsimp [S]; ring)
  have hRInt (j : ℕ) (hj : j < m) : Integrable (R j) P := (hSInt j).mono' (hRMeas j hj)
    ((hLe j hj).mono (fun ω h => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hd j) (abs_nonneg _))]
      exact h))
  let C := ε*σ^2 + (K + (4*ε)⁻¹)*M
  have hSExp (j : ℕ) : (∫ ω, S j ω ∂P) = C*d j := by
    have hi : Integrable (fun ω => ε * (D j ω)^2) P := (hDInt j).const_mul ε
    change (∫ ω, ε*(D j ω)^2 + (K + (4*ε)⁻¹)*M*d j ∂P) = _
    rw [integral_add hi (integrable_const _), integral_const_mul, hDExp j, integral_const,
      probReal_univ, one_smul]
    dsimp [C]
    ring
  change (∫ ω, ∑ j ∈ Finset.range m, R j ω ∂P) ≤ _
  rw [integral_finsetSum _ (fun j hj => hRInt j (Finset.mem_range.mp hj))]
  calc
    _ ≤ ∑ j ∈ Finset.range m, ∫ ω, S j ω ∂P := Finset.sum_le_sum fun j hj =>
      integral_mono_ae (hRInt j (Finset.mem_range.mp hj)) (hSInt j) (hLe j (Finset.mem_range.mp hj))
    _ = _ := by
      simp only [hSExp, ← Finset.mul_sum, d, C]
      rw [Finset.sum_range_sub (fun j => (t j : ℝ)) m]

end LevyProbe
