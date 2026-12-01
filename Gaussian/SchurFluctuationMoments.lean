module

public import Gaussian.SchurFluctuation
import Comparison.ResolventHeight
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Finite Gaussian moments needed to use Schur centering in covariance estimates. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal

namespace LevyProbe

/-- Every coordinate of an actual Gaussian perturbation has all finite moments. -/
theorem memLp_gaussianFrom_coordinate {n : ℕ} (u : UpperEntries n) (s : ℝ)
    (a : UpperIndex n) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun y : UpperEntries n => y a) p (gaussianFrom u s) := by
  let P := Measure.pi fun _ : UpperIndex n => gaussianReal 0 1
  let g := gaussianFromStandardUpper u s
  let μ := gaussianFrom u s
  let X (x : UpperEntries n) := x a
  have hEval : MeasurePreserving X P (gaussianReal 0 1) := measurePreserving_eval _ a
  have hX : MemLp X p P := by
    have h := memLp_id_gaussianReal' (μ := 0) (v := 1) p hp
    rw [← hEval.map_eq] at h
    exact h.comp_of_map hEval.measurable.aemeasurable
  let d := Real.sqrt s*((Real.sqrt n)⁻¹*(if a.val.1 = a.val.2 then Real.sqrt 2 else 1))
  have hG : X ∘ g = fun x => u a+d*X x := by
    funext x
    unfold X g gaussianFromStandardUpper d
    simp only [Function.comp_apply]
    ring
  have hF : MemLp (X ∘ g) p P := by
    rw [hG]
    exact (memLp_const (u a)).add (hX.const_mul d)
  have hg : MeasurePreserving g P μ :=
    ⟨measurable_gaussianFromStandardUpper u s,map_gaussianFromStandardUpper u s⟩
  change MemLp X p μ
  rw [← hg.map_eq]
  exact (memLp_map_measure_iff hEval.measurable.aestronglyMeasurable hg.measurable.aemeasurable).2 hF

/-- Masked Gaussian Schur fluctuations are square-integrable at every positive height. -/
theorem memLp_gaussianSchurFluctuation {n : ℕ} (u : UpperEntries n) (s : ℝ)
    (i : Fin n) (S : Finset (Fin n)) (E η : ℝ) (hη : 0 < η) :
    MemLp (fun y : UpperEntries n => gaussianSchurFluctuation y s i S E η) 2 (gaussianFrom u s) := by
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := by
    unfold μ
    rw [← map_gaussianFromStandardUpper]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_gaussianFromStandardUpper u s).aemeasurable).2 inferInstance
  let _ : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let J := {j : Fin n // j ≠ i}
  let A (y : UpperEntries n) := excludedSchurCoefficient y i S E η
  let r (j : J) (y : UpperEntries n) : ℂ := symmetricFill y i j
  have hR (j : J) : MemLp (r j) 4 μ :=
    (memLp_gaussianFrom_coordinate u s (rowUpperIndex i j.val) (by norm_num)).ofReal
  have hM (j k : J) : Measurable (fun y => A y j k) :=
    measurable_excludedSchurCoefficient i S j k E η hη.ne'
  have hB (y : UpperEntries n) (j k : J) : ‖A y j k‖ ≤ η⁻¹ := by
    unfold A excludedSchurCoefficient
    rw [Matrix.of_apply]
    by_cases h : j.val ∈ S ∨ k.val ∈ S
    · rw [ite_eq_left h,norm_zero]
      positivity
    · rw [ite_eq_right h]
      exact norm_resolventEntry_le_inv_height _ _ _ E hη
  have hC (j k : J) : MemLp (fun y => A y j k) 2 μ := by
    refine (memLp_const (η⁻¹ : ℝ)).of_le (hM j k).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro y
    simpa only [Real.norm_of_nonneg (inv_nonneg.mpr hη.le)] using hB y j k
  have hP' (j k : J) : MemLp (fun y => r j y*(A y j k*r k y)) 2 μ := by
    have hPair := MemLp.fun_mul (hR j) (hR k) (r := (2 : ℝ≥0∞))
    refine hPair.of_le_mul (c := η⁻¹) ((hR j).aestronglyMeasurable.mul ((hM j k).aestronglyMeasurable.mul
      (hR k).aestronglyMeasurable)) (Filter.Eventually.of_forall ?_)
    intro y
    simp only [norm_mul]
    calc
      _ = ‖A y j k‖*(‖r j y‖*‖r k y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hB y j k) (by positivity)
  have hQuad : MemLp (fun y => realRowQuadraticForm (A y) (fun j => symmetricFill y i j)) 2 μ := by
    simp only [realRowQuadraticForm,dotProduct,Matrix.mulVec,Finset.mul_sum]
    exact memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun k _ => hP' j k
  have hTrace : MemLp (fun y => (A y).trace) 2 μ := by
    unfold Matrix.trace
    exact memLp_finsetSum _ fun j _ => hC j j
  exact hQuad.sub (hTrace.const_mul _)

end LevyProbe
