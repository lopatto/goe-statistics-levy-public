module

public import Gaussian.DeformedShiftDenominatorVariance
public import Gaussian.DeformedShiftResponseReferenceMoment

/-! The actual Schur moment calculations use square-mean approximations
of the cavity trace and its derivative directly. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The denominator variance is bounded using the true cavity square
mean around any deterministic trace reference. -/
theorem integral_norm_sq_centered_deformedShiftSchurDenominator_le_of_reference
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) (c : ℂ) :
    let μ := gaussianFrom u t
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
    let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
    (∫ w, ‖A w-(∫ v, A v ∂μ)‖^2 ∂μ) ≤
      3*(t^2*(∫ w, ‖m w-c‖^2 ∂μ)+2*t/(n : ℝ)+(∫ w, ‖Q w‖^2 ∂μ)) := by
  intro μ A m Q
  let v := z-(symmetricFill u i i : ℂ)+(t : ℂ)*c
  let X (w : UpperEntries n) := m w-c
  let d (w : UpperEntries n) := (gaussianDiagonalIncrement u w i : ℂ)
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hm := measurable_normalizedMinorResolventTrace i z.re hz
  have hm₂ : MemLp m 2 μ := (memLp_const (|z.im|⁻¹ : ℝ)).of_le hm.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact
      norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz)
  have hX₂ : MemLp X 2 μ := hm₂.sub (memLp_const c)
  have hd₂ : MemLp d 2 μ :=
    ((memLp_gaussianFrom_coordinate u t (rowUpperIndex i i) (by norm_num)).sub
      (memLp_const (symmetricFill u i i))).ofReal
  have hQ₂ : MemLp Q 2 μ := memLp_gaussianSchurFluctuation_empty_of_ne u hu i ht z.re hz
  have hA₂ : MemLp A 2 μ := memLp_deformedShiftSchurDenominator_of_ne u hu i ht hz
  have hd : (∫ w, ‖d w‖^2 ∂μ) = 2*t/(n : ℝ) := by
    simp only [d,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simpa [pow_two] using integral_mul_gaussianDiagonalIncrement u ht i i
  have hEq (w : UpperEntries n) : A w-v = (t : ℂ)*X w-d w+Q w := by
    unfold A
    rw [deformedShiftSchurDenominator_eq_minor_add_fluctuation u w i t z.re hz,Complex.re_add_im]
    dsimp only [v,X,m,d,Q]
    ring
  have hPt (w : UpperEntries n) : ‖A w-v‖^2 ≤ 3*(t^2*‖X w‖^2+‖d w‖^2+‖Q w‖^2) := by
    rw [hEq]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) 2).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
    nlinarith only [sq_nonneg (t*‖X w‖-‖d w‖),sq_nonneg (t*‖X w‖-‖Q w‖),
      sq_nonneg (‖d w‖-‖Q w‖)]
  have hXI := (hX₂.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).const_mul (t^2)
  have hdI := hd₂.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hQI := hQ₂.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  refine (integral_norm_sq_sub_mean_le_sub_const hA₂ v).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (((hXI.add hdI).add hQI).const_mul 3) (ae_of_all _ hPt)).trans_eq ?_
  rw [integral_const_mul,integral_add' (hXI.add hdI) hQI,integral_add' hXI hdI,integral_const_mul,hd]

/-- The true response about the deterministic free derivative is bounded
by the conditional Ward term plus the reference error of the minor-square trace. -/
theorem integral_norm_sq_deformedShiftSchurTraceResponse_sub_freeDeriv_le_of_reference
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0) :
    let μ := gaussianFrom u t
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
    let S (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z
    let c := deriv (deformedFreeStieltjesComplex u t) z
    let a := |z.im|
    (∫ w, ‖B w-(t : ℂ)*c‖^2 ∂μ) ≤
      (4*t^2/((n : ℝ)*a^3))*(∫ w, |(normalizedMinorResolventTrace w i z.re z.im).im| ∂μ)+
        2*t^2*(∫ w, ‖S w-c‖^2 ∂μ) := by
  intro μ B S c a
  let Q (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z.re z.im
  let Y (w : UpperEntries n) := S w-c
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hS₂ : MemLp S 2 μ := (memLp_const (a⁻¹^2 : ℝ)).of_le
    (measurable_normalizedMinorResolventSquareTraceComplex i hz).aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_normalizedMinorResolventSquareTraceComplex_le w i hz)
  have hY₂ : MemLp Y 2 μ := hS₂.sub (memLp_const c)
  have hQ₂ : MemLp Q 2 μ := memLp_deformedShiftSchurTraceResponseCentered_of_ne u hu i ht.le z.re hz
  have hEq (w : UpperEntries n) : B w-(t : ℂ)*c = Q w+(t : ℂ)*Y w := by
    simp only [B,Q,Y,S,deformedShiftSchurTraceResponseCentered,normalizedMinorResolventSquareTraceComplex,
      Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  have hPt (w : UpperEntries n) : ‖B w-(t : ℂ)*c‖^2 ≤ 2*‖Q w‖^2+2*t^2*‖Y w‖^2 := by
    rw [hEq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    nlinarith only [sq_nonneg (‖Q w‖-t*‖Y w‖)]
  have hiQ := (hQ₂.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).const_mul (2:ℝ)
  have hiY := (hY₂.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).const_mul (2*t^2)
  have hQ := integral_norm_sq_deformedShiftSchurTraceResponseCentered_le_of_ne u hu i ht.le hz
    (integrable_abs_im_normalizedMinorResolventTrace u i t hz)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hiQ.add hiY)
    (ae_of_all _ hPt)).trans ?_
  rw [integral_add' hiQ hiY,integral_const_mul,integral_const_mul]
  refine add_le_add ?_ le_rfl
  exact (mul_le_mul_of_nonneg_left hQ (by norm_num)).trans_eq (by ring)

end LevyProbe
