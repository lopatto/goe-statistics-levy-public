module

public import Gaussian.GOE
public import Gaussian.DysonOUGenerator

/-! The Gaussian expectation of the finite reciprocal-gap perturbation coefficient. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- The second moment of a centered real Gaussian is its variance. -/
theorem integral_sq_gaussianReal_zero_mean (v : NNReal) :
    (∫ z : ℝ, z^2 ∂gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable (integral_id_gaussianReal (μ := 0))] at h
  exact h

private theorem goe_offDiagonal_square {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Integrable (fun w => (symmetricFill w i j)^2) (goe n) ∧
      (∫ w, (symmetricFill w i j)^2 ∂goe n) = (n : ℝ)⁻¹ := by
  let p : UpperIndex n := ⟨(min i j, max i j), min_le_max⟩
  let v : NNReal := ⟨(n : ℝ)⁻¹, by positivity⟩
  let ν (q : UpperIndex n) := gaussianReal 0
    (⟨(if q.val.1 = q.val.2 then 2 else 1) / (n : ℝ), by positivity⟩ : NNReal)
  let _ : ∀ q, IsProbabilityMeasure (ν q) := fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hp : p.val.1 ≠ p.val.2 := by
    rcases le_total i j with h | h
    · simpa only [p, min_eq_left h, max_eq_right h] using hij
    · simpa only [p, min_eq_right h, max_eq_left h] using hij.symm
  have hv : ν p = gaussianReal 0 v := by
    unfold ν
    apply congrArg (gaussianReal 0)
    apply NNReal.eq
    change (if p.val.1 = p.val.2 then 2 else 1) / (n : ℝ) = (n : ℝ)⁻¹
    rw [ite_eq_right hp, one_div]
  have hm : MeasurePreserving (fun w => symmetricFill w i j) (goe n) (gaussianReal 0 v) := by
    rw [← hv]
    exact measurePreserving_eval ν p
  have hSq : Integrable (fun z : ℝ => z^2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have hMoment := integral_sq_gaussianReal_zero_mean v
  refine ⟨hm.integrable_comp_of_integrable hSq, ?_⟩
  have h := integral_map (μ := goe n) hm.measurable.aemeasurable (f := fun z : ℝ => z^2)
    (by fun_prop)
  rw [hm.map_eq] at h
  exact h.symm.trans hMoment

/-- The mean of the second-order perturbation coefficient is the real Dyson reciprocal-gap drift. -/
theorem integral_goe_reciprocalGapCoefficient_eq_dysonRepulsion {n : ℕ}
    (d : Fin n → ℝ) (i : Fin n) :
    (∫ w, ∑ j ∈ Finset.univ.erase i, (symmetricFill w i j)^2 / (d i - d j) ∂goe n) =
      dysonRepulsion d i := by
  have hSq (j : Fin n) (hj : j ∈ Finset.univ.erase i) :=
    goe_offDiagonal_square (Finset.ne_of_mem_erase hj).symm
  simp_rw [div_eq_mul_inv]
  rw [integral_finsetSum _ (fun j hj => (hSq j hj).1.mul_const _), dysonRepulsion, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_mul_const, (hSq j hj).2]

end LevyProbe
