module

public import Gaussian.DeformedShiftDenominatorStability
public import Gaussian.DeformedShiftDenominatorRowMoments
import Gaussian.SchurWickBilinearScaled

/-! The actual Gaussian Schur denominator has the native bulk floor on a
measurable event with quantified exceptional probability. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace LevyProbe

/-- The native minor trace event and the two actual Gaussian concentration
events give the pointwise floor needed for the Schur ratio. -/
theorem exists_good_deformedShiftSchurDenominator_floor
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {c M K L : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hFreeLo : c ≤ |(deformedFreeStieltjesComplex u t z).im|)
    (hFreeHi : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|)) :
    let a := |z.im|
    let d := (2*L)*(Real.sqrt t*(Real.sqrt n)⁻¹*Real.sqrt 2)
    let q := t/(n : ℝ)*(200000*L^2*Real.sqrt ((n : ℝ)*(M+K/((n : ℝ)*a))/a))
    t*K/((n : ℝ)*a)+d+q ≤ t*c/2 →
    ∃ H : Set (UpperEntries n), MeasurableSet H ∧ H ⊆ G ∧
      (gaussianFrom u t).real Hᶜ ≤ (gaussianFrom u t).real Gᶜ+4*Real.exp (-L^2) ∧
      ∀ w ∈ H, a+t*c/2 ≤ ‖deformedShiftSchurDenominator w i z.re z.im‖ := by
  intro a d q hSmall
  let μ := gaussianFrom u t
  let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
  let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
  let Δ (w : UpperEntries n) := symmetricFill w i i-symmetricFill u i i
  let J := {j : Fin n // j ≠ i}
  let R (w : UpperEntries n) := minorResolvent w i z.re z.im
  let U (w : UpperEntries n) := t/(n : ℝ)*(200000*L^2*Real.sqrt (squaredFrobenius (R w)))
  let D := {w | d < |Δ w|}
  let B := {w | U w < ‖Q w‖}
  let H := (Gᶜ ∪ (D ∪ B))ᶜ
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hA : 0 < a := abs_pos.mpr hz
  have hR (j k : J) : Measurable (fun w => R w j k) := measurable_minorResolvent_apply i j k z.re hz
  have hU : Measurable U := by
    unfold U
    apply Measurable.const_mul
    apply Measurable.const_mul
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun k _ => (hR j k).norm.pow_const 2
  have hQform (w : UpperEntries n) :
      Q w = realRowQuadraticForm (R w) (fun j => symmetricFill w i j)-
        ((t/(n : ℝ) : ℝ):ℂ)*(R w).trace := by
    simp only [Q,R,gaussianSchurFluctuation,excludedSchurCoefficient_empty _ _ _ _ hz]
  have hQ : Measurable Q := by
    rw [show Q = (fun w => realRowQuadraticForm (R w) (fun j => symmetricFill w i j)-
      ((t/(n : ℝ) : ℝ):ℂ)*(R w).trace) from funext hQform]
    exact measurable_centeredGaussianRowForm R (fun w j => symmetricFill w i j) (t/(n : ℝ))
      hR (fun j => measurable_pi_apply (rowUpperIndex i j.val))
  have hD : MeasurableSet D := measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((measurable_pi_apply (rowUpperIndex i i)).sub_const _))
  have hB : MeasurableSet B := measurableSet_lt hU hQ.norm
  have hDP : μ.real D ≤ 2*Real.exp (-L^2) :=
    measureReal_gaussianFrom_diagonalIncrement_le u ht i (zero_le_one.trans hL)
  have hBP : μ.real B ≤ 2*Real.exp (-L^2) := by
    simpa only [B,U,μ,R,squaredFrobenius,hQform] using
      measureReal_gaussianFrom_minorRow_quadraticTrace_le u hu i ht z.re z.im hz L hL
  have hP : μ.real Hᶜ ≤ μ.real Gᶜ+4*Real.exp (-L^2) := by
    simp only [H,compl_compl]
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans ?_))
    linarith only [hDP,hBP]
  refine ⟨H,(hG.compl.union (hD.union hB)).compl,?_,hP,?_⟩
  · intro w hw
    by_contra h
    exact hw (mem_union_left _ h)
  intro w hw
  have hwG : w ∈ G := by
    by_contra h
    exact hw (mem_union_left _ h)
  have hwD : |Δ w| ≤ d := le_of_not_gt fun h => hw (mem_union_right _ (mem_union_left _ h))
  have hwQ : ‖Q w‖ ≤ U w := le_of_not_gt fun h => hw (mem_union_right _ (mem_union_right _ h))
  let F := deformedFreeStieltjesComplex u t z
  have hm : |(m w).im| ≤ M+K/((n : ℝ)*a) := by
    calc
      _ = |F.im+(m w-F).im| := by rw [Complex.sub_im]; congr 1; ring
      _ ≤ |F.im|+|(m w-F).im| := abs_add_le _ _
      _ ≤ _ := add_le_add hFreeHi ((Complex.abs_im_le_norm _).trans (hLocal w hwG))
  have hUq : U w ≤ q := by
    simp only [U,q,R,squaredFrobenius_minorResolvent_eq_abs_im_normalizedTrace w i z.re hz]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) hA.le))
      (by positivity)) (by positivity)
  apply abs_height_add_half_densityTime_le_norm_of_deformedShift_reference_close u i ht.le hz hFreeLo
  rw [deformedShiftSchurDenominator_eq_minor_add_fluctuation u w i t z.re hz,Complex.re_add_im]
  change ‖z-(symmetricFill u i i : ℂ)+(t : ℂ)*m w-(Δ w : ℂ)+Q w-
    (z-(symmetricFill u i i : ℂ)+(t : ℂ)*F)‖ ≤ _
  rw [show z-(symmetricFill u i i : ℂ)+(t : ℂ)*m w-(Δ w : ℂ)+Q w-
      (z-(symmetricFill u i i : ℂ)+(t : ℂ)*F) = (t : ℂ)*(m w-F)-(Δ w : ℂ)+Q w by ring]
  refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hLocal w hwG) ht.le) hwD)
    (hwQ.trans hUq)).trans ?_
  convert hSmall using 1
  ring

end LevyProbe
