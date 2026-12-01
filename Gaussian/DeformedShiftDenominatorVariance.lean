module

public import Gaussian.DeformedShiftDenominatorApproximation
public import Gaussian.DeformedShiftSchurNonrealMoments
public import Gaussian.SchurFluctuationAveragingDiagonal
public import Gaussian.ShiftCenteredSecondMoment

/-! The ensemble-centered denominator separates the three actual Gaussian sources. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The exact shifted Schur denominator is square integrable on both
nonreal half-planes. -/
theorem memLp_deformedShiftSchurDenominator_of_ne
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) :
    MemLp (fun w => deformedShiftSchurDenominator w i z.re z.im) 2 (gaussianFrom u t) := by
  let μ := gaussianFrom u t
  let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
  let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
  let d (w : UpperEntries n) := (gaussianDiagonalIncrement u w i : ℂ)
  let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
  let v := z-(symmetricFill u i i : ℂ)
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hm : MemLp m 2 μ := (memLp_const (|z.im|⁻¹ : ℝ)).of_le
    (measurable_normalizedMinorResolventTrace i z.re hz).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact
      norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz)
  have hd : MemLp d 2 μ :=
    ((memLp_gaussianFrom_coordinate u t (rowUpperIndex i i) (by norm_num)).sub
      (memLp_const (symmetricFill u i i))).ofReal
  have hQ : MemLp Q 2 μ := memLp_gaussianSchurFluctuation_empty_of_ne u hu i ht z.re hz
  have he (w : UpperEntries n) : A w=v+(t : ℂ)*m w-d w+Q w := by
    simpa only [A,v,m,d,Q,Complex.re_add_im] using
      deformedShiftSchurDenominator_eq_minor_add_fluctuation u w i t z.re hz
  have hSum : MemLp (fun w => v+(t : ℂ)*m w-d w+Q w) 2 μ :=
    (((memLp_const v).add (hm.const_mul (t : ℂ))).sub hd).add hQ
  exact (memLp_congr_ae (ae_of_all _ he)).2 hSum

/-- The square-centered denominator has the cavity trace error, the exact
diagonal variance, and the conditional row Wick contribution. The row
moment can be supplied by the local-law Ward estimate. -/
theorem integral_norm_sq_centered_deformedShiftSchurDenominator_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {K : ℝ} (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|)) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
    (∫ w, ‖A w-(∫ v, A v ∂μ)‖^2 ∂μ) ≤
      3*(t^2*((K/((n : ℝ)*a))^2+(2/a)^2*μ.real Gᶜ)+2*t/(n : ℝ)+(∫ w, ‖Q w‖^2 ∂μ)) := by
  intro μ a A Q
  let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
  let c := deformedFreeStieltjesComplex u t z
  let X (w : UpperEntries n) := m w-(∫ v, m v ∂μ)
  let d (w : UpperEntries n) := (gaussianDiagonalIncrement u w i : ℂ)
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hm : Measurable m := measurable_normalizedMinorResolventTrace i z.re hz
  have hmCap (w : UpperEntries n) : ‖m w‖ ≤ a⁻¹ := norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz
  have hm₂ : MemLp m 2 μ := (memLp_const (a⁻¹ : ℝ)).of_le hm.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact hmCap w)
  have hX₂ : MemLp X 2 μ := hm₂.sub (memLp_const _)
  have hd₂ : MemLp d 2 μ :=
    ((memLp_gaussianFrom_coordinate u t (rowUpperIndex i i) (by norm_num)).sub
      (memLp_const (symmetricFill u i i))).ofReal
  have hQ₂ : MemLp Q 2 μ := memLp_gaussianSchurFluctuation_empty_of_ne u hu i ht z.re hz
  have hA₂ : MemLp A 2 μ := memLp_deformedShiftSchurDenominator_of_ne u hu i ht hz
  have hCap (w : UpperEntries n) : ‖m w-c‖ ≤ 2/a := by
    refine (norm_sub_le _ _).trans ((add_le_add (hmCap w)
      (norm_deformedFreeStieltjesComplex_le_inv_abs_height (Nat.zero_lt_of_lt i.isLt) u ht hz)).trans_eq ?_)
    change a⁻¹+a⁻¹ = 2/a
    ring
  have hX : (∫ w, ‖X w‖^2 ∂μ) ≤ (K/((n : ℝ)*a))^2+(2/a)^2*μ.real Gᶜ :=
    integral_norm_sq_sub_mean_le_of_good_event (μ := μ) hm c hG (by positivity) hLocal hCap
  have hd : (∫ w, ‖d w‖^2 ∂μ) = 2*t/(n : ℝ) := by
    simp only [d,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simpa [pow_two] using integral_mul_gaussianDiagonalIncrement u ht i i
  have hEq (w : UpperEntries n) : A w-(∫ v, A v ∂μ) = (t : ℂ)*X w-d w+Q w := by
    change deformedShiftSchurDenominator w i z.re z.im -
      (∫ v, deformedShiftSchurDenominator v i z.re z.im ∂gaussianFrom u t) = _
    rw [integral_deformedShiftSchurDenominator_eq_minorMean_nonreal u hu i ht hz]
    rw [deformedShiftSchurDenominator_eq_minor_add_fluctuation u w i t z.re hz,Complex.re_add_im]
    dsimp only [X,m,d,Q,μ]
    ring
  have hPt (w : UpperEntries n) : ‖A w-(∫ v, A v ∂μ)‖^2 ≤
      3*(t^2*‖X w‖^2+‖d w‖^2+‖Q w‖^2) := by
    rw [hEq]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) 2).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
    nlinarith only [sq_nonneg (t*‖X w‖-‖d w‖),sq_nonneg (t*‖X w‖-‖Q w‖),
      sq_nonneg (‖d w‖-‖Q w‖)]
  have hXI := (hX₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul (t^2)
  have hdI := hd₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hQI := hQ₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hAC : MemLp (fun w => A w-(∫ v, A v ∂μ)) 2 μ := hA₂.sub (memLp_const _)
  have hAI := hAC.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hMono := integral_mono hAI (((hXI.add hdI).add hQI).const_mul 3) hPt
  refine hMono.trans ?_
  rw [integral_const_mul,integral_add' (hXI.add hdI) hQI,integral_add' hXI hdI,integral_const_mul,hd]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hX (sq_nonneg t)) le_rfl) le_rfl) (by norm_num)

end LevyProbe
