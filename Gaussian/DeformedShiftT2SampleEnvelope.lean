module

public import Gaussian.DeformedShiftT2SiteDeletionResidual
public import Gaussian.DeformedShiftDenominatorVariance
import Gaussian.GOEConditioning
import TauCeti.Analysis.Matrix.L2OpNorm

/-! A square-integrable Gaussian row majorant controls the stochastic
two-height T2 kernel on every half-plane bounded away from the real axis. -/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace LevyProbe

private theorem norm_realRowQuadraticForm_le_rowProductSum
    {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℂ) (v : J → ℝ) :
    ‖realRowQuadraticForm A v‖ ≤ ‖A‖*(∑ j, ∑ k, |v j*v k|) := by
  have hEq : realRowQuadraticForm A v = ∑ j, ∑ k, ((v j*v k : ℝ) : ℂ)*A j k := by
    simp only [realRowQuadraticForm,dotProduct,Matrix.mulVec,Finset.mul_sum,Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hEq, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm ‖A‖]
  exact mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_l2_opNorm A j k) (abs_nonneg _)

/-- The two ensemble-centered Schur functions and the true centered
deletion trace have one sample envelope at any positive height floor. -/
theorem exists_deformedShift_t2_sample_envelope
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {e : ℝ} (he : 0 < e) :
    let μ := gaussianFrom u t
    let A (z : ℂ) (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let B (z : ℂ) (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
    let D (z : ℂ) := deformedShiftDeletionTrace i z
    ∃ K : UpperEntries n → ℝ, MemLp K 2 μ ∧ (∀ w, 0 ≤ K w) ∧
      ∀ (w : UpperEntries n) (z : ℂ), e ≤ |z.im| →
        ‖A z w-deformedShiftMeanSchurDenominator u i t z‖ ≤ K w ∧
        ‖B z w-(∫ v, B z v ∂μ)‖ ≤ K w ∧ ‖D z w-(∫ v, D z v ∂μ)‖ ≤ K w := by
  intro μ A B D
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let _ : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let J := {j : Fin n // j ≠ i}
  let v (j : Fin n) (w : UpperEntries n) := symmetricFill w j i
  let T (w : UpperEntries n) := ∑ j : J, ∑ k : J, |v j w*v k w|
  let H (w : UpperEntries n) := |v i w|+(e⁻¹+(e⁻¹)^2)*T w
  let K (w : UpperEntries n) := H w+(∫ w, H w ∂μ)+4/e
  have hV (j : Fin n) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (v j) p μ :=
    memLp_gaussianFrom_coordinate u t (rowUpperIndex j i) hp
  have hT : MemLp T 2 μ := by
    unfold T
    apply memLp_finsetSum
    intro j _
    apply memLp_finsetSum
    intro k _
    simpa only [Real.norm_eq_abs] using
      ((hV j (by norm_num : (4:ℝ≥0∞) ≠ ∞)).fun_mul (hV k (by norm_num : (4:ℝ≥0∞) ≠ ∞)) (r := 2)).norm
  have hH : MemLp H 2 μ := by
    change MemLp ((fun w => |v i w|) + fun w => (e⁻¹+(e⁻¹)^2)*T w) 2 μ
    simpa only [Real.norm_eq_abs] using ((hV i (by norm_num : (2:ℝ≥0∞) ≠ ∞)).norm.add
      (hT.const_mul (e⁻¹+(e⁻¹)^2)))
  have hH₀ (w : UpperEntries n) : 0 ≤ H w := by
    unfold H T
    positivity
  have hHI : Integrable H μ := hH.integrable (by norm_num)
  have hHm : 0 ≤ ∫ w, H w ∂μ := integral_nonneg hH₀
  have hK : MemLp K 2 μ := (hH.add (memLp_const _)).add (memLp_const _)
  refine ⟨K,hK,fun w => by unfold K; positivity,?_⟩
  intro w z hz
  let a := |z.im|
  have ha : 0 < a := he.trans_le hz
  have hZ : z.im ≠ 0 := abs_pos.mp ha
  let G (w : UpperEntries n) := minorResolvent w i z.re z.im
  have hG (w : UpperEntries n) : ‖G w‖ ≤ e⁻¹ :=
    (opNorm_minorResolvent_le_inv_abs_height w i z.re hZ).trans (inv_anti₀ he hz)
  have hG₂ (w : UpperEntries n) : ‖G w*G w‖ ≤ (e⁻¹)^2 := by
    rw [pow_two]
    exact (norm_mul_le _ _).trans (mul_le_mul (hG w) (hG w) (norm_nonneg _) (by positivity))
  have hT₀ (w : UpperEntries n) : 0 ≤ T w := by unfold T; positivity
  have hRawA (y : UpperEntries n) : ‖A z y-z‖ ≤ H y := by
    unfold A
    rw [deformedShiftSchurDenominator_eq_quadratic y i z.re hZ,Complex.re_add_im]
    change ‖z-(v i y : ℂ)+realRowQuadraticForm (G y) (fun j => v j y)-z‖ ≤ H y
    rw [show z-(v i y : ℂ)+realRowQuadraticForm (G y) (fun j => v j y)-z =
      -(v i y : ℂ)+realRowQuadraticForm (G y) (fun j => v j y) by ring]
    change ‖-(v i y : ℂ)+realRowQuadraticForm (G y) (fun j : J => v j y)‖ ≤
      |v i y|+(e⁻¹+(e⁻¹)^2)*T y
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg,Complex.norm_real,Real.norm_eq_abs]
    · refine ((norm_realRowQuadraticForm_le_rowProductSum (G y) (fun j => v j y)).trans
        (mul_le_mul_of_nonneg_right (hG y) (hT₀ y))).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (hT₀ y)
  have hRawB (y : UpperEntries n) : ‖B z y‖ ≤ H y := by
    unfold B
    rw [deformedShiftSchurTraceResponse_eq_realRowQuadraticForm_of_ne y i z.re hZ]
    change ‖realRowQuadraticForm (G y*G y) (fun j : J => v j y)‖ ≤
      |v i y|+(e⁻¹+(e⁻¹)^2)*T y
    refine ((norm_realRowQuadraticForm_le_rowProductSum (G y*G y) (fun j => v j y)).trans
      (mul_le_mul_of_nonneg_right (hG₂ y) (hT₀ y))).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ e⁻¹)) (hT₀ y)).trans
      (le_add_of_nonneg_left (abs_nonneg _))
  have hAI : Integrable (A z) μ := (memLp_deformedShiftSchurDenominator_of_ne u hu i ht hZ).integrable (by norm_num)
  have hAmean : (∫ y, A z y-z ∂μ) = deformedShiftMeanSchurDenominator u i t z-z := by
    rw [integral_sub hAI (integrable_const _),integral_const,probReal_univ,one_smul]
    rfl
  have hBI : Integrable (B z) μ := (memLp_deformedShiftSchurTraceResponse_nat_of_ne u hu i ht hZ
    (by decide : 0 < (2:ℕ))).integrable (by norm_num)
  have hAB (z₀ : UpperEntries n → ℂ) (hz₀ : Integrable z₀ μ) (hP : ∀ y, ‖z₀ y‖ ≤ H y) :
      ‖z₀ w-(∫ y, z₀ y ∂μ)‖ ≤ H w+(∫ w, H w ∂μ) := by
    exact (norm_sub_le _ _).trans (add_le_add (hP w) ((norm_integral_le_integral_norm _).trans
      (integral_mono hz₀.norm hHI hP)))
  have hA' := hAB (fun y => A z y-z) (hAI.sub (integrable_const _)) hRawA
  rw [hAmean,sub_sub_sub_cancel_right] at hA'
  have hK' : H w+(∫ w, H w ∂μ) ≤ K w := le_add_of_nonneg_right (by positivity)
  refine ⟨hA'.trans hK',(hAB (B z) hBI hRawB).trans hK',?_⟩
  have hDD (y : UpperEntries n) : ‖D z y‖ ≤ 2/e :=
    (norm_deformedShiftDeletionTrace_le i hZ y).trans (div_le_div_of_nonneg_left (by norm_num) he hz)
  have hDmean : ‖∫ y, D z y ∂μ‖ ≤ 2/e := by
    have h := norm_integral_le_of_norm_le (μ := μ) (f := D z) (integrable_const (2/e)) (ae_of_all _ hDD)
    rwa [integral_const,probReal_univ,one_smul] at h
  have hDel : ‖D z w-(∫ v, D z v ∂μ)‖ ≤ 4/e :=
    (norm_sub_le _ _).trans ((add_le_add (hDD w) hDmean).trans_eq (by ring))
  exact hDel.trans (le_add_of_nonneg_left (add_nonneg (hH₀ w) hHm))

end LevyProbe
