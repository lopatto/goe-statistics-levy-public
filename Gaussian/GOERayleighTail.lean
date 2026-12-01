module

public import Gaussian.GOEOperatorCap
public import Gaussian.GOETraceNoise
import Comparison.GaussianCutoffTail
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Exact one-dimensional Gaussian tails for the GOE Rayleigh observation. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Rigidity
open scoped BigOperators NNReal RealInnerProductSpace

namespace LevyProbe

private def goeQuadraticRankOne {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : Herm ℝ n :=
  Herm.ofPair (fun q => y q.val.1 * y q.val.2)

private theorem toMatrix_goeQuadraticRankOne {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    (goeQuadraticRankOne y).toMatrix = vecMulVec y.ofLp y.ofLp := by
  unfold goeQuadraticRankOne
  rw [toMatrix_ofPair_real_eq_symmetricFill]
  ext i j
  rcases le_total i j with h|h
  · simp [symmetricFill,Matrix.vecMulVec_apply,min_eq_left h,max_eq_right h]
  · simp [symmetricFill,Matrix.vecMulVec_apply,min_eq_right h,max_eq_left h,mul_comm]

private theorem norm_goeQuadraticRankOne_sq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ‖goeQuadraticRankOne y‖^2 = (‖y‖^2)^2 := by
  rw [Herm.norm_sq_eq,toMatrix_goeQuadraticRankOne]
  simp only [Matrix.vecMulVec_apply,norm_mul,mul_pow]
  rw [EuclideanSpace.norm_sq_eq,pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem inner_goeQuadraticRankOne {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (x : UpperEntries n) :
    ⟪goeQuadraticRankOne y,Herm.ofPair x⟫ = goeQuadratic x y := by
  rw [Herm.inner_eq_trace,toMatrix_goeQuadraticRankOne,toMatrix_ofPair_real_eq_symmetricFill,
    Matrix.trace_mul_comm,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec]
  unfold goeQuadratic
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [RCLike.re_to_real, star_trivial]
  rw [Matrix.ofLp_toEuclideanCLM]

theorem measurable_goeQuadratic {n : ℕ} :
    Measurable (fun p : UpperEntries n × EuclideanSpace ℝ (Fin n) => goeQuadratic p.1 p.2) := by
  have hr : Measurable (goeQuadraticRankOne (n := n)) := by
    unfold goeQuadraticRankOne
    apply (Herm.measurable_ofPair (𝕜 := ℝ) n).comp
    apply measurable_pi_iff.mpr
    intro q
    have h (i : Fin n) : Measurable (fun y : EuclideanSpace ℝ (Fin n) => y i) :=
      (continuous_apply i).measurable.comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable
    exact (h q.val.1).mul (h q.val.2)
  simp only [← inner_goeQuadraticRankOne]
  exact (hr.comp measurable_snd).inner ((Herm.measurable_ofPair (𝕜 := ℝ) n).comp measurable_fst)

/-- The quadratic observation is centered Gaussian with variance
two over N times the fourth power of the Euclidean vector norm. -/
theorem map_goe_goeQuadratic {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    (goe n).map (goeQuadratic · y) =
      gaussianReal 0 (2/(n : ℝ)*(‖y‖^2)^2).toNNReal := by
  have h := map_scaled_goe_inner (goeQuadraticRankOne y) (s := 1) zero_le_one
  simp only [Real.sqrt_one,one_smul,mul_one,inner_goeQuadraticRankOne,
    norm_goeQuadraticRankOne_sq] at h
  rw [show (fun w : UpperEntries n => w) = id from rfl,Measure.map_id] at h
  exact h

/-- The normalized fixed-vector Rayleigh observation has a dimension-dependent
Gaussian tail, with the exact normalization of the manuscript GOE. -/
theorem measureReal_goe_abs_goeQuadratic_gt_le {n : ℕ} (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) (hy : y ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    (goe n).real {x | R*‖y‖^2 < |goeQuadratic x y|} ≤
      2*Real.exp (-(R^2/4)*(n : ℝ)) := by
  let v := (2/(n : ℝ)*(‖y‖^2)^2).toNNReal
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hY : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hv' : (v : ℝ) = 2/(n : ℝ)*(‖y‖^2)^2 :=
    Real.coe_toNNReal _ (by positivity)
  have hv : 0 < (v : ℝ) := by
    rw [hv']
    exact mul_pos (div_pos (by norm_num) hN) (pow_pos (pow_pos hY _) _)
  have hp : Measurable (fun x : UpperEntries n => (x,y)) := measurable_prodMk_right
  have hQ := (measurable_goeQuadratic (n := n)).comp hp
  change Measurable (fun x : UpperEntries n => goeQuadratic x y) at hQ
  let S := {z : ℝ | R*‖y‖^2 < |z|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_id.abs
  have hMap : Measure.map (goeQuadratic · y) (goe n) = gaussianReal 0 v :=
    map_goe_goeQuadratic y
  have hReal : (goe n).real ((goeQuadratic · y) ⁻¹' S) =
      (gaussianReal 0 v).real S := by
    rw [← map_measureReal_apply hQ hS,hMap]
  change (goe n).real ((goeQuadratic · y) ⁻¹' S) ≤ _
  rw [hReal]
  have h := gaussianReal_abs_tail_le_variance hv (show 0 ≤ R*‖y‖^2 by positivity)
  have hExponent : -(R*‖y‖^2)^2/(2*(v : ℝ)) = -(R^2/4)*(n : ℝ) := by
    rw [hv']
    field_simp [hN.ne',hY.ne']
    <;> ring
  rwa [hExponent] at h

end LevyProbe
