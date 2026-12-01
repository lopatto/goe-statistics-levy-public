module

public import Gaussian.MatrixBrownianQuadraticNoise

/-! Expected squared size of the actual real upper Brownian increments on a deterministic grid. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

private theorem norm_sq_upperEntries_le_sum_sq {n : ℕ} (w : UpperEntries n) :
    ‖w‖^2 ≤ ∑ q, (w q)^2 := by
  let S := ∑ q, (w q)^2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun q _ => sq_nonneg (w q))
  have hW : ‖w‖ ≤ Real.sqrt S := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).2 fun q => by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt hS, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun q _ => sq_nonneg (w q)) (Finset.mem_univ q)
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hW).trans_eq (Real.sq_sqrt hS)

/-- The expected squared upper-coordinate supremum norm is bounded by the sum of the coordinate
variances of the actual real Brownian increment. -/
theorem integrable_and_integral_sq_norm_matrixBrownian_sub_le {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsPreBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let I (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B t ω -
      TauCeti.Probability.matrixBrownian 1 n H₀ B s ω)
    Integrable (fun ω => ‖I ω‖^2) P ∧
      (∫ ω, ‖I ω‖^2 ∂P) ≤ ∑ q : UpperIndex n, (upperGOEVariance (t-s) q : ℝ) := by
  intro I
  let v := upperGOEVariance (n := n) (t-s)
  let ν := (goe n).map (fun w : UpperEntries n => Real.sqrt (↑(t-s : ℝ≥0)) • w)
  have hLaw : HasLaw I ν P := hasLaw_realUpperEntries_matrixBrownian_sub hB hInd H₀ hst
  have hCoord (q : UpperIndex n) : HasLaw (fun ω => I ω q) (gaussianReal 0 (v q)) P :=
    (⟨(measurable_pi_apply q).aemeasurable, map_scaled_goe_coordinate q (t-s).2⟩ :
      HasLaw (fun w => w q) (gaussianReal 0 (v q)) ν).comp hLaw
  have hCoordInt (q : UpperIndex n) : Integrable (fun ω => (I ω q)^2) P := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := v q) 2).integrable_sq
    rw [← (hCoord q).map_eq] at h
    exact h.comp_aemeasurable (hCoord q).aemeasurable
  have hCoordMoment (q : UpperIndex n) : (∫ ω, (I ω q)^2 ∂P) = (v q : ℝ) := by
    rw [← integral_map (hCoord q).aemeasurable (f := fun z : ℝ => z^2)
        (by fun_prop), (hCoord q).map_eq, integral_sq_gaussianReal_zero_mean]
  have hS : Integrable (fun ω => ∑ q : UpperIndex n, (I ω q)^2) P :=
    integrable_finsetSum _ fun q _ => hCoordInt q
  have hNorm : Integrable (fun ω => ‖I ω‖^2) P :=
    hS.mono_nonneg (hLaw.aemeasurable.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => sq_nonneg ‖I ω‖) (ae_of_all _ fun ω => norm_sq_upperEntries_le_sum_sq (I ω))
  refine ⟨hNorm, (integral_mono hNorm hS fun ω => norm_sq_upperEntries_le_sum_sq (I ω)).trans_eq ?_⟩
  rw [integral_finsetSum _ (fun q _ => hCoordInt q)]
  exact Finset.sum_congr rfl fun q _ => hCoordMoment q

/-- Along any deterministic monotone grid, the expected sum of squared matrix increments is
bounded by the elapsed time times the sum of the unit GOE variances. -/
theorem integral_sum_sq_norm_matrixBrownian_grid_le {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsPreBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) :
    let I (j : ℕ) (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t (j+1)) ω -
      TauCeti.Probability.matrixBrownian 1 n H₀ B (t j) ω)
    (∫ ω, ∑ j ∈ Finset.range m, ‖I j ω‖^2 ∂P) ≤
      ((t m : ℝ) - (t 0 : ℝ)) * ∑ q : UpperIndex n, (upperGOEVariance 1 q : ℝ) := by
  intro I
  let d (j : ℕ) := t (j+1) - t j
  have hJ (j : ℕ) := integrable_and_integral_sq_norm_matrixBrownian_sub_le
    hB hInd H₀ (ht (Nat.le_succ j))
  rw [integral_finsetSum _ (fun j _ => (hJ j).1)]
  calc
    _ ≤ ∑ j ∈ Finset.range m, ∑ q : UpperIndex n, (upperGOEVariance (d j) q : ℝ) :=
      Finset.sum_le_sum fun j _ => (hJ j).2
    _ = _ := by
      have hVar (j : ℕ) (q : UpperIndex n) : (upperGOEVariance (d j) q : ℝ) =
          (d j : ℝ) * (upperGOEVariance 1 q : ℝ) := by
        simp only [coe_upperGOEVariance, NNReal.coe_one, one_mul]
      simp_rw [hVar, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ← NNReal.coe_sum, ← NNReal.coe_sub (ht (Nat.zero_le m))]
      exact congrArg (fun z : ℝ≥0 => (z : ℝ) * ∑ q : UpperIndex n, (upperGOEVariance 1 q : ℝ))
        (Finset.sum_range_tsub ht m)

end LevyProbe
