module

public import Gaussian.SchurFluctuationAveragingDiagonal
import Gaussian.LinearRowConcentration
import Mathlib.Probability.Independence.Basic

/-! Gaussian concentration for the weighted diagonal time increment. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The diagonal coordinates of the standard Gaussian upper array have the
standard Gaussian product law on the site indices. -/
theorem measurePreserving_gaussianUpperDiagonal (n : ℕ) :
    MeasurePreserving (fun x : UpperEntries n => fun i : Fin n => x (rowUpperIndex i i))
      (Measure.pi fun _ : UpperIndex n => gaussianReal 0 1)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  let P := Measure.pi fun _ : UpperIndex n => gaussianReal 0 1
  let a (i : Fin n) := rowUpperIndex i i
  have ha : Function.Injective a := by
    intro i j h
    simpa only [a,rowUpperIndex,min_self] using congrArg (fun b : UpperIndex n => b.val.1) h
  have hInd : iIndepFun (fun b (x : UpperEntries n) => x b) P :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hm (i : Fin n) : Measurable (fun x : UpperEntries n => x (a i)) :=
    measurable_pi_apply (a i)
  refine ⟨Measurable.of_eval hm,?_⟩
  change P.map (fun x i => x (a i)) = _
  rw [(hInd.precomp ha).map_fun_eq_pi_map (fun i => (hm i).aemeasurable)]
  apply congrArg (fun m : Fin n → Measure ℝ => Measure.pi m)
  funext i
  exact (measurePreserving_eval (fun _ : UpperIndex n => gaussianReal 0 1) (a i)).map_eq

/-- A deterministic complex weighted diagonal increment is an actual Gaussian
linear form with the diagonal GOE variance. -/
theorem measureReal_gaussianDiagonalWeightedSum_gt_le {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {s : ℝ} (hs : 0 ≤ s) (q : Fin n → ℂ)
    {L : ℝ} (hL : 0 ≤ L) :
    (gaussianFrom u s).real
      {y | 4*L*Real.sqrt ((2*s/(n : ℝ))*(∑ i, ‖q i‖^2)) <
        ‖∑ i, q i*(gaussianDiagonalIncrement u y i : ℂ)‖} ≤ 4*Real.exp (-L^2) := by
  let d := Real.sqrt s*(Real.sqrt n)⁻¹*Real.sqrt 2
  let A (i : Fin n) := (d : ℂ)*q i
  let a (i : Fin n) := rowUpperIndex i i
  let g := gaussianFromStandardUpper u s
  let P := Measure.pi fun _ : UpperIndex n => gaussianReal 0 1
  let Pd := Measure.pi fun _ : Fin n => gaussianReal 0 1
  let D (x : UpperEntries n) (i : Fin n) := x (a i)
  let t := 4*L*Real.sqrt ((2*s/(n : ℝ))*(∑ i, ‖q i‖^2))
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : d^2 = 2*s/(n : ℝ) := by
    unfold d
    rw [mul_pow,mul_pow,inv_pow,Real.sq_sqrt hs,Real.sq_sqrt hnR.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hNorm : (∑ i, ‖A i‖^2) = (2*s/(n : ℝ))*(∑ i, ‖q i‖^2) := by
    simp only [A,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,hd]
    rw [Finset.mul_sum]
  have hD (x : UpperEntries n) (i : Fin n) : gaussianDiagonalIncrement u (g x) i = d*D x i := by
    have hi : (a i).val.1 = (a i).val.2 := by simp [a,rowUpperIndex]
    change g x (a i) - u (a i) = _
    simp only [g,gaussianFromStandardUpper,hi,ite_eq_left,add_sub_cancel_left,D,d]
    ring
  have hForm (x : UpperEntries n) :
      (∑ i, q i*(gaussianDiagonalIncrement u (g x) i : ℂ)) = realRowLinearForm A (D x) := by
    unfold realRowLinearForm
    exact Finset.sum_congr rfl fun i _ => by rw [hD,Complex.ofReal_mul]; unfold A; ring
  have hMeas (i : Fin n) :
      Measurable (fun y : UpperEntries n => (gaussianDiagonalIncrement u y i : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply (a i)).sub_const _)
  have hSet : MeasurableSet {y : UpperEntries n | t <
      ‖∑ i, q i*(gaussianDiagonalIncrement u y i : ℂ)‖} :=
    measurableSet_lt measurable_const
      ((Finset.measurable_fun_sum _ fun i _ => (hMeas i).const_mul (q i)).norm)
  have hSetD : MeasurableSet {x : Fin n → ℝ | t < ‖realRowLinearForm A x‖} := by
    unfold realRowLinearForm
    refine measurableSet_lt measurable_const ((Finset.measurable_fun_sum _ fun i _ => ?_).norm)
    exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)).const_mul (A i)
  have hMap : MeasurePreserving D P Pd := measurePreserving_gaussianUpperDiagonal n
  change (gaussianFrom u s).real {y | t <
    ‖∑ i, q i*(gaussianDiagonalIncrement u y i : ℂ)‖} ≤ _
  rw [← map_gaussianFromStandardUpper, map_measureReal_apply
    (measurable_gaussianFromStandardUpper u s) hSet]
  change P.real {x | t < ‖∑ i, q i*(gaussianDiagonalIncrement u (g x) i : ℂ)‖} ≤ _
  simp_rw [hForm]
  change P.real (D ⁻¹' {x | t < ‖realRowLinearForm A x‖}) ≤ _
  rw [← map_measureReal_apply hMap.measurable hSetD,hMap.map_eq]
  have h := measureReal_gaussianRow_linear_deviation_le A hL
  rwa [hNorm] at h

/-- The weighted diagonal increment has logarithmic Gaussian tails at the
microscopic trace scale. -/
theorem measureReal_gaussianDiagonalPoleAverage_gt_le {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (hη : 0 < η)
    {w : ℂ} (hηw : η ≤ w.im) {c A L : ℝ} (hc : 0 < c) (hcw : c*s ≤ w.im)
    (hA : 0 ≤ A) (hTrace : (stieltjesVector (fun i => symmetricFill u i i) w).im ≤ A)
    (hL : 0 ≤ L) :
    (gaussianFrom u s).real
      {y | 4*L*Real.sqrt (2*A/c)*((n : ℝ)*η)⁻¹ <
        ‖∑ i, ((inversePole (fun j => symmetricFill u j j) w i)^2/(n : ℂ)) *
          (gaussianDiagonalIncrement u y i : ℂ)‖} ≤ 4*Real.exp (-L^2) := by
  let _ : IsProbabilityMeasure (gaussianFrom u s) := by
    rw [← map_gaussianFromStandardUpper]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_gaussianFromStandardUpper u s).aemeasurable).2 inferInstance
  let q (i : Fin n) := (inversePole (fun j => symmetricFill u j j) w i)^2/(n : ℂ)
  let N := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hv := hη.trans_le hηw
  have h₄ := (averagingInversePole_weight_bounds hn (fun i => symmetricFill u i i) hv hTrace).2
  have hWeights : (∑ i, ‖q i‖^2) ≤ A/(N*w.im^3) := by
    simp only [q,norm_div,norm_pow,Complex.norm_natCast,div_pow,← pow_mul]
    rw [← Finset.sum_div]
    exact (div_le_div_of_nonneg_right h₄ (sq_nonneg _)).trans_eq (by
      unfold N; field_simp [hN.ne',hv.ne'])
  have hsRatio : s/w.im ≤ c⁻¹ := (div_le_iff₀ hv).2 (by
    have h := mul_le_mul_of_nonneg_left hcw (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at h)
  have hηRatio : (η/w.im)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg hη.le hv.le) ((div_le_one hv).2 hηw) 2
  have hSq : (2*s/N)*(∑ i, ‖q i‖^2) ≤ (2*A/c)*((N*η)⁻¹)^2 := by
    calc
      _ ≤ (2*s/N)*(A/(N*w.im^3)) :=
        mul_le_mul_of_nonneg_left hWeights (by positivity)
      _ = (2*A*((N*η)⁻¹)^2)*(s/w.im)*(η/w.im)^2 := by
        field_simp [hN.ne',hη.ne',hv.ne']
      _ ≤ (2*A*((N*η)⁻¹)^2)*c⁻¹*1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hsRatio (by positivity)) hηRatio (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hCap : 4*L*Real.sqrt ((2*s/N)*(∑ i, ‖q i‖^2)) ≤
      4*L*Real.sqrt (2*A/c)*(N*η)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSq) (by positivity)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
    ring
  refine (measureReal_mono ?_).trans (measureReal_gaussianDiagonalWeightedSum_gt_le hn u hs q hL)
  intro y hy
  exact hCap.trans_lt hy

end LevyProbe
