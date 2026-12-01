module

public import Gaussian.SchurFluctuationAveragingMoments
public import Gaussian.SchurFluctuationAveragingScales
import Gaussian.GOEConditioning
import Gaussian.GOEQuadraticNoise
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration

/-! Mean-square control for the diagonal Gaussian increment in the Schur response. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The diagonal increment of a Gaussian deformation at a fixed coordinate. -/
def gaussianDiagonalIncrement {n : ℕ} (u y : UpperEntries n) (i : Fin n) : ℝ :=
  symmetricFill y i i - symmetricFill u i i

/-- The diagonal Gaussian coordinates are centered and pairwise orthogonal,
with the diagonal GOE variance `2s/n`. -/
theorem integral_mul_gaussianDiagonalIncrement {n : ℕ} (u : UpperEntries n)
    {s : ℝ} (hs : 0 ≤ s) (i j : Fin n) :
    (∫ y, gaussianDiagonalIncrement u y i * gaussianDiagonalIncrement u y j
      ∂(gaussianFrom u s)) = if i = j then 2*s/(n : ℝ) else 0 := by
  let P := Measure.pi fun _ : UpperIndex n => gaussianReal 0 1
  let g := gaussianFromStandardUpper u s
  let a (k : Fin n) := rowUpperIndex k k
  let X (b : UpperIndex n) (x : UpperEntries n) := x b
  let d := Real.sqrt s*(Real.sqrt n)⁻¹*Real.sqrt 2
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hd : d^2 = 2*s/(n : ℝ) := by
    unfold d
    rw [mul_pow,mul_pow,inv_pow,Real.sq_sqrt hs,Real.sq_sqrt hn.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hEval (b : UpperIndex n) : MeasurePreserving (X b) P (gaussianReal 0 1) :=
    measurePreserving_eval _ b
  have ha : Function.Injective a := by
    intro k l h
    simpa only [a,rowUpperIndex,min_self] using congrArg (fun b : UpperIndex n => b.val.1) h
  have hD (x : UpperEntries n) (k : Fin n) : gaussianDiagonalIncrement u (g x) k = d*X (a k) x := by
    have hk : (a k).val.1 = (a k).val.2 := by simp [a,rowUpperIndex]
    change g x (a k) - u (a k) = _
    simp only [g,gaussianFromStandardUpper,hk,ite_eq_left,add_sub_cancel_left,X,d]
    ring
  have hStd :
      (∫ x, X (a i) x * X (a j) x ∂P) = if i = j then (1 : ℝ) else 0 := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      simp only [← pow_two]
      rw [← integral_map (hEval (a i)).measurable.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun t : ℝ => t^2) (Measure.map (X (a i)) P)),
        (hEval (a i)).map_eq,integral_sq_gaussianReal_zero_mean]
      norm_num
    · rw [ite_eq_right h]
      have hInd : iIndepFun X P := iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
      have hZero (b : UpperIndex n) : (∫ x, X b x ∂P) = 0 := by
        change (∫ x, id (X b x) ∂P) = 0
        rw [← integral_map (hEval b).measurable.aemeasurable
          (measurable_id.aestronglyMeasurable : AEStronglyMeasurable id (Measure.map (X b) P)),
          (hEval b).map_eq]
        exact integral_id_gaussianReal (μ := 0) (v := 1)
      rw [(hInd.indepFun (ha.ne h)).integral_fun_mul_eq_mul_integral
        (hEval (a i)).measurable.aestronglyMeasurable (hEval (a j)).measurable.aestronglyMeasurable,
        hZero,hZero,mul_zero]
  have hMeas (k : Fin n) : Measurable (fun y => gaussianDiagonalIncrement u y k) :=
    (measurable_pi_apply (a k)).sub_const _
  have hMeasMul : Measurable (fun y => gaussianDiagonalIncrement u y i *
      gaussianDiagonalIncrement u y j) := (hMeas i).mul (hMeas j)
  rw [← map_gaussianFromStandardUpper,integral_map
    (measurable_gaussianFromStandardUpper u s).aemeasurable hMeasMul.aestronglyMeasurable]
  change (∫ x, gaussianDiagonalIncrement u (g x) i * gaussianDiagonalIncrement u (g x) j ∂P) = _
  simp_rw [hD]
  have hMul (x : UpperEntries n) : d*X (a i) x*(d*X (a j) x) =
      d^2*(X (a i) x*X (a j) x) := by ring
  simp_rw [hMul]
  rw [integral_const_mul,hStd,hd]
  split <;> simp

private theorem memLp_gaussianDiagonalIncrement {n : ℕ} (u : UpperEntries n)
    (s : ℝ) (i : Fin n) :
    MemLp (fun y => (gaussianDiagonalIncrement u y i : ℂ)) 2 (gaussianFrom u s) :=
  ((memLp_gaussianFrom_coordinate u s (rowUpperIndex i i) (by norm_num)).sub
    (memLp_const (symmetricFill u i i))).ofReal

private theorem integral_star_mul_gaussianDiagonalIncrement {n : ℕ} (u : UpperEntries n)
    {s : ℝ} (hs : 0 ≤ s) (i j : Fin n) :
    (∫ y, star (gaussianDiagonalIncrement u y i : ℂ)*(gaussianDiagonalIncrement u y j : ℂ)
      ∂(gaussianFrom u s)) = if i = j then ((2*s/(n : ℝ) : ℝ) : ℂ) else 0 := by
  simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal,
    integral_mul_gaussianDiagonalIncrement u hs i j]
  split <;> simp

/-- The diagonal time noise contributes at the microscopic mean-square scale
after weighting by the squared deterministic characteristic poles. -/
theorem integral_norm_sq_gaussianDiagonalPoleAverage_le {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (hη : 0 < η)
    {w : ℂ} (hηw : η ≤ w.im) {c A : ℝ} (hc : 0 < c) (hcw : c*s ≤ w.im)
    (hA : 0 ≤ A) (hTrace : (stieltjesVector (fun i => symmetricFill u i i) w).im ≤ A) :
    (∫ y, ‖∑ i, ((inversePole (fun j => symmetricFill u j j) w i)^2/(n : ℂ)) *
      (gaussianDiagonalIncrement u y i : ℂ)‖^2 ∂(gaussianFrom u s)) ≤
        (2*A/c)*(((n : ℝ)*η)⁻¹)^2 := by
  let μ := gaussianFrom u s
  let X (i : Fin n) (y : UpperEntries n) : ℂ := gaussianDiagonalIncrement u y i
  let g (i : Fin n) := inversePole (fun j => symmetricFill u j j) w i
  let z (i : Fin n) := (g i)^2/(n : ℂ)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hv : 0 < w.im := hη.trans_le hηw
  have hNη : 0 < (n : ℝ)*η := mul_pos hN hη
  have hDiag (i : Fin n) : (∫ y, ‖X i y‖^2 ∂μ) = 2*s/(n : ℝ) := by
    change (∫ y, ‖(gaussianDiagonalIncrement u y i : ℂ)‖^2 ∂μ) = _
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp_rw [pow_two]
    exact (integral_mul_gaussianDiagonalIncrement u hs i i).trans (ite_eq_left rfl)
  have hCov (i j : Fin n) (hij : i ≠ j) :
      ‖∫ y, star (X i y)*X j y ∂μ‖ ≤ 0 := by
    simp only [X,μ,integral_star_mul_gaussianDiagonalIncrement u hs i j,ite_eq_right hij,norm_zero]
    exact le_rfl
  have hMoment := integral_norm_sq_weightedSum_le μ X z
    (memLp_gaussianDiagonalIncrement u s) (by norm_num : (0 : ℝ) ≤ 0)
    (fun i => (hDiag i).le) hCov
  simp only [zero_mul,add_zero] at hMoment
  have hWeight : (∑ i, ‖z i‖^2) ≤ A/((n : ℝ)*w.im^3) := by
    have h₄ := (averagingInversePole_weight_bounds hn (fun i => symmetricFill u i i) hv hTrace).2
    simp only [z,norm_div,norm_pow,Complex.norm_natCast,div_pow,← pow_mul]
    rw [← Finset.sum_div]
    calc
      _ ≤ (A*(n : ℝ)/w.im^3)/(n : ℝ)^2 := div_le_div_of_nonneg_right h₄ (sq_nonneg _)
      _ = _ := by field_simp [hN.ne',hv.ne']
  have hsRatio : s/w.im ≤ c⁻¹ :=
    (div_le_iff₀ hv).2 (by
      have h := mul_le_mul_of_nonneg_left hcw (inv_nonneg.mpr hc.le)
      rwa [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at h)
  have hηRatio : (η/w.im)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg hη.le hv.le) ((div_le_one hv).2 hηw) 2
  refine hMoment.trans ((mul_le_mul_of_nonneg_left hWeight (by positivity)).trans ?_)
  calc
    _ = (2*A*((((n : ℝ)*η)⁻¹)^2))*(s/w.im)*(η/w.im)^2 := by
      field_simp [hN.ne',hη.ne',hv.ne']
    _ ≤ (2*A*((((n : ℝ)*η)⁻¹)^2))*c⁻¹*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsRatio (by positivity)) hηRatio (sq_nonneg _) (by positivity)
    _ = _ := by ring

end LevyProbe
