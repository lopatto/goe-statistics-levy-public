module

public import Gaussian.ShiftWeightedHolomorphy
public import Gaussian.DeformedShiftT2DeletionError
public import Gaussian.DeformedShiftCavitySpectral
import Gaussian.SchurFluctuationMoments
import Gaussian.GOEConditioning
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The actual Schur denominator differentiates to one plus its row
response after taking expectations under the integrable T2 weights. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Topology

namespace LevyProbe

/-- The weighted expectation of one minor resolvent entry differentiates
exactly to the corresponding entry of the resolvent square. -/
theorem hasDerivAt_integral_mul_minorResolventEntry {n : ℕ}
    {μ : Measure (UpperEntries n)} (i : Fin n) (j k : {j : Fin n // j ≠ i})
    {W : UpperEntries n → ℂ} (hW : Measurable W) (hWI : Integrable W μ)
    {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (fun q : ℂ => ∫ w, W w*minorResolvent w i q.re q.im j k ∂μ)
      (∫ w, W w*(minorResolvent w i z.re z.im*minorResolvent w i z.re z.im) j k ∂μ) z := by
  let F (q : ℂ) (w : UpperEntries n) := minorResolvent w i q.re q.im j k
  let L := (Matrix.entryLinearMap ℂ ℂ j k : Matrix _ _ ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hD (w : UpperEntries n) (q : ℂ) (hq : q.im ≠ 0) :
      HasDerivAt (fun v : ℂ => F v w)
        ((minorResolvent w i q.re q.im*minorResolvent w i q.re q.im) j k) q :=
    L.hasFDerivAt.comp_hasDerivAt q (hasDerivAt_minorResolvent_complex w i hq)
  have hCap (w : UpperEntries n) (q : ℂ) (hq : q.im ≠ 0) : ‖F q w‖ ≤ 1/|q.im|^1 := by
    simpa only [pow_one,one_div] using
      (Matrix.norm_apply_le_l2_opNorm (minorResolvent w i q.re q.im) j k).trans
        (opNorm_minorResolvent_le_inv_abs_height w i q.re hq)
  have h := hasDerivAt_integral_mul_nonreal_of_integrable_weight_pow (F := F) hW hWI
    (fun q hq => measurable_minorResolvent_apply i j k q.re hq)
    (fun w q hq => (hD w q hq).differentiableAt) 1 zero_le_one hCap hz
  have hEq (w : UpperEntries n) := (hD w z hz).deriv
  simpa only [hEq] using h

private theorem realRowQuadraticForm_eq_sum_weighted_entries
    {J : Type*} [Fintype J] (A : Matrix J J ℂ) (r : J → ℝ) :
    realRowQuadraticForm A r = ∑ j, ∑ k, ((r j : ℂ)*(r k : ℂ))*A j k := by
  simp only [realRowQuadraticForm,dotProduct,Matrix.mulVec,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- With any measurable square-integrable sample weight, the derivative
of the exact weighted denominator is the true weighted response plus
its constant part. This is a two-half-plane statement. -/
theorem hasDerivAt_integral_mul_deformedShiftSchurDenominator
    {n : ℕ} (u : UpperEntries n) (i : Fin n) (t : ℝ)
    {W : UpperEntries n → ℂ} (hW : Measurable W) (hW₂ : MemLp W 2 (gaussianFrom u t))
    {z : ℂ} (hz : z.im ≠ 0) :
    let μ := gaussianFrom u t
    HasDerivAt (fun q : ℂ => ∫ w, W w*deformedShiftSchurDenominator w i q.re q.im ∂μ)
      (∫ w, W w*(1+deformedShiftSchurTraceResponse w i z.re z.im) ∂μ) z := by
  intro μ
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let _ : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let J := {j : Fin n // j ≠ i}
  let r (j : Fin n) (w : UpperEntries n) : ℂ := (symmetricFill w j i : ℂ)
  let U (j k : J) (w : UpperEntries n) := W w*(r j w*r k w)
  let R (v : ℂ) (w : UpperEntries n) := minorResolvent w i v.re v.im
  let T (v : ℂ) (w : UpperEntries n) := realRowQuadraticForm (R v w) (fun j => symmetricFill w j i)
  let B (v : ℂ) (w : UpperEntries n) := realRowQuadraticForm (R v w*R v w) (fun j => symmetricFill w j i)
  have hRowM (j : Fin n) : Measurable (r j) :=
    Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (rowUpperIndex j i))
  have hRow (j : Fin n) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (r j) p μ :=
    (memLp_gaussianFrom_coordinate u t (rowUpperIndex j i) hp).ofReal
  have hUm (j k : J) : Measurable (U j k) := hW.mul ((hRowM j).mul (hRowM k))
  have hUI (j k : J) : Integrable (U j k) μ := memLp_one_iff_integrable.1
    (hW₂.fun_mul ((hRow j (by norm_num : (4:ℝ≥0∞) ≠ ∞)).fun_mul
      (hRow k (by norm_num : (4:ℝ≥0∞) ≠ ∞)) (r := 2)) (r := 1))
  have hWI : Integrable W μ := hW₂.integrable (by norm_num)
  have hdI : Integrable (fun w => W w*r i w) μ := memLp_one_iff_integrable.1
    (hW₂.fun_mul (hRow i (by norm_num : (2:ℝ≥0∞) ≠ ∞)) (r := 1))
  have hR (v : ℂ) (hv : v.im ≠ 0) (j k : J) :
      Integrable (fun w => U j k w*R v w j k) μ :=
    (hUI j k).mul_bdd (measurable_minorResolvent_apply i j k v.re hv).aestronglyMeasurable
      (ae_of_all _ fun w => (Matrix.norm_apply_le_l2_opNorm (R v w) j k).trans
        (opNorm_minorResolvent_le_inv_abs_height w i v.re hv))
  have hR₂ (v : ℂ) (hv : v.im ≠ 0) (j k : J) :
      Integrable (fun w => U j k w*(R v w*R v w) j k) μ := by
    have hm (a b : J) : Measurable (fun w => R v w a b) := measurable_minorResolvent_apply i a b v.re hv
    have hSq : Measurable (fun w => (R v w*R v w) j k) := by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_fun_sum _ fun l _ => (hm j l).mul (hm l k)
    refine (hUI j k).mul_bdd (c := (|v.im|⁻¹)^2) hSq.aestronglyMeasurable (ae_of_all _ fun w =>
      (Matrix.norm_apply_le_l2_opNorm (R v w*R v w) j k).trans ((norm_mul_le _ _).trans ?_))
    rw [pow_two]
    exact mul_le_mul (opNorm_minorResolvent_le_inv_abs_height w i v.re hv)
      (opNorm_minorResolvent_le_inv_abs_height w i v.re hv) (norm_nonneg _) (by positivity)
  have hT (v : ℂ) (w : UpperEntries n) : W w*T v w = ∑ j, ∑ k, U j k w*R v w j k := by
    unfold T U r
    simp only [realRowQuadraticForm_eq_sum_weighted_entries,Finset.mul_sum,mul_assoc]
    rfl
  have hB (v : ℂ) (w : UpperEntries n) : W w*B v w = ∑ j, ∑ k, U j k w*(R v w*R v w) j k := by
    unfold B U r
    simp only [realRowQuadraticForm_eq_sum_weighted_entries,Finset.mul_sum,mul_assoc]
    rfl
  have hTI (v : ℂ) (hv : v.im ≠ 0) : Integrable (fun w => W w*T v w) μ := by
    simp_rw [hT]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hR v hv j k
  have hBI (v : ℂ) (hv : v.im ≠ 0) : Integrable (fun w => W w*B v w) μ := by
    simp_rw [hB]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hR₂ v hv j k
  have hId (v : ℂ) (hv : v.im ≠ 0) :
      (∫ w, W w*deformedShiftSchurDenominator w i v.re v.im ∂μ) =
        (∫ w, W w ∂μ)*v-(∫ w, W w*r i w ∂μ)+∑ j, ∑ k, ∫ w, U j k w*R v w j k ∂μ := by
    simp_rw [deformedShiftSchurDenominator_eq_quadratic _ i v.re hv,Complex.re_add_im]
    change (∫ w, W w*(v-r i w+T v w) ∂μ) = _
    simp_rw [mul_add,mul_sub]
    have h₁ : Integrable (fun w => W w*v) μ := hWI.mul_const v
    have h₂ : Integrable (fun w => W w*v-W w*r i w) μ := h₁.sub hdI
    rw [integral_add h₂ (hTI v hv),integral_sub h₁ hdI,integral_mul_const]
    simp_rw [hT]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hR v hv j k)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hR v hv j k
  have hN : ∀ᶠ v : ℂ in 𝓝 z, v.im ≠ 0 :=
    ((isClosed_eq Complex.continuous_im continuous_const).isOpen_compl).mem_nhds hz
  have hSum (j : J) : HasDerivAt (fun v : ℂ => ∑ k, ∫ w, U j k w*R v w j k ∂μ)
      (∑ k, ∫ w, U j k w*(R z w*R z w) j k ∂μ) z :=
    HasDerivAt.fun_sum fun k _ => hasDerivAt_integral_mul_minorResolventEntry i j k (hUm j k) (hUI j k) hz
  have hSum₂ : HasDerivAt (fun v : ℂ => ∑ j, ∑ k, ∫ w, U j k w*R v w j k ∂μ)
      (∑ j, ∑ k, ∫ w, U j k w*(R z w*R z w) j k ∂μ) z :=
    HasDerivAt.fun_sum fun j _ => hSum j
  have hD := (((hasDerivAt_id z).const_mul (∫ w, W w ∂μ)).sub_const (∫ w, W w*r i w ∂μ)).add hSum₂
  rw [mul_one] at hD
  have hVal : (∫ w, W w*(1+deformedShiftSchurTraceResponse w i z.re z.im) ∂μ) =
      (∫ w, W w ∂μ)+∑ j, ∑ k, ∫ w, U j k w*(R z w*R z w) j k ∂μ := by
    simp_rw [deformedShiftSchurTraceResponse_eq_realRowQuadraticForm_of_ne _ i z.re hz]
    change (∫ w, W w*(1+B z w) ∂μ) = _
    simp_rw [mul_add,mul_one]
    rw [integral_add hWI (hBI z hz)]
    simp_rw [hB]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hR₂ z hz j k)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hR₂ z hz j k
  rw [hVal]
  exact hD.congr_of_eventuallyEq (hN.mono fun v hv => hId v hv)

end LevyProbe
