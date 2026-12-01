module

public import Gaussian.ShiftHelfferScalar
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Holomorphy of the measurable weighted spectral integrals in the loop equation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- A bounded complex spectral weight integrated against a power of the pole. -/
def shiftWeightedComplexPole {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : Ω → ℝ) (W : Ω → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ w, W w * ((v w : ℂ) - z)⁻¹ ^ k ∂μ

theorem norm_inv_spectralSubComplex_le_inv_im (a : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖((a : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ (abs_pos.mpr hz)
  simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
    Complex.abs_im_le_norm ((a : ℂ)-z)

theorem integrable_shiftWeightedComplexPole_integrand {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → ℝ} (hv : Measurable v)
    {W : Ω → ℂ} (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M)
    (k : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun w => W w * ((v w : ℂ)-z)⁻¹ ^ k) μ := by
  have hR : Measurable (fun w => ((v w : ℂ)-z)⁻¹) :=
    ((Complex.continuous_ofReal.measurable.comp hv).sub_const z).inv
  refine (integrable_const (M * |z.im|⁻¹ ^ k)).mono'
    (hW.mul (hR.pow_const k)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul (hWM w) (pow_le_pow_left₀ (norm_nonneg _)
    (norm_inv_spectralSubComplex_le_inv_im (v w) hz) _) (pow_nonneg (norm_nonneg _) _) hM

private theorem hasDerivAt_complexPole_pow (a : ℝ) (k : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (fun u : ℂ => ((a : ℂ)-u)⁻¹ ^ k)
      ((k : ℂ) * ((a : ℂ)-z)⁻¹ ^ (k+1)) z := by
  have hz' : (a : ℂ)-z ≠ 0 := by
    intro h
    apply hz
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] using
      congrArg Complex.im h
  have hD : HasDerivAt (fun u : ℂ => (a : ℂ)-u) (-1) z := by
    simpa only [zero_sub, id_eq] using (hasDerivAt_const z (a : ℂ)).fun_sub (hasDerivAt_id z)
  have hR : HasDerivAt (fun u : ℂ => ((a : ℂ)-u)⁻¹) (((a : ℂ)-z)⁻¹ ^ 2) z := by
    simpa only [neg_neg, one_div, inv_pow] using hD.fun_inv hz'
  have hP := hR.pow k
  by_cases hk : k = 0
  · simpa [hk] using (hasDerivAt_const z (1 : ℂ))
  · convert hP using 1
    rw [show k+1 = k-1+2 by omega, pow_add]
    ring

/-- The derivative exists throughout the nonreal plane, with exactly the
next pole power. The same local height controls all real spectral parameters. -/
theorem hasDerivAt_shiftWeightedComplexPole {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → ℝ} (hv : Measurable v)
    {W : Ω → ℂ} (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M)
    (k : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (shiftWeightedComplexPole μ v W k)
      ((k : ℂ) * shiftWeightedComplexPole μ v W (k+1) z) z := by
  let ε := |z.im|/2
  let S := {u : ℂ | ε < |u.im|}
  let R (u : ℂ) (w : Ω) := ((v w : ℂ)-u)⁻¹
  let F (u : ℂ) (w : Ω) := W w * R u w ^ k
  let D (u : ℂ) (w : Ω) := W w * ((k : ℂ) * R u w ^ (k+1))
  have hε : 0 < ε := half_pos (abs_pos.mpr hz)
  have hS : S ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds
      (show z ∈ S from half_lt_self (abs_pos.mpr hz))
  have hRm (u : ℂ) : Measurable (R u) :=
    ((Complex.continuous_ofReal.measurable.comp hv).sub_const u).inv
  have hFm (u : ℂ) : Measurable (F u) := hW.mul ((hRm u).pow_const _)
  have hDm (u : ℂ) : Measurable (D u) :=
    hW.mul (((hRm u).pow_const _).const_mul _)
  have hFI : Integrable (F z) μ :=
    integrable_shiftWeightedComplexPole_integrand hv hW hM hWM k hz
  have hNonreal (u : ℂ) (hu : u ∈ S) : u.im ≠ 0 :=
    abs_pos.mp (hε.trans hu)
  have hB (w : Ω) (u : ℂ) (hu : u ∈ S) : ‖D u w‖ ≤ M * ((k : ℝ) * ε⁻¹ ^ (k+1)) := by
    have hR : ‖R u w‖ ≤ ε⁻¹ :=
      (norm_inv_spectralSubComplex_le_inv_im (v w) (hNonreal u hu)).trans (inv_anti₀ hε hu.le)
    change ‖W w * ((k : ℂ) * R u w ^ (k+1))‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_mul (hWM w) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hR _) (Nat.cast_nonneg _)) (by positivity) hM
  have hD (w : Ω) (u : ℂ) (hu : u ∈ S) : HasDerivAt (fun t => F t w) (D u w) u :=
    (hasDerivAt_complexPole_pow (v w) k (hNonreal u hu)).const_mul _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (μ := μ) hS (Eventually.of_forall fun u => (hFm u).aestronglyMeasurable)
    hFI (hDm z).aestronglyMeasurable (ae_of_all _ hB) (integrable_const _) (ae_of_all _ hD)).2
  have hVal : (∫ w, D z w ∂μ) = (k : ℂ) * shiftWeightedComplexPole μ v W (k+1) z := by
    unfold shiftWeightedComplexPole
    simp only [D, mul_left_comm (W _), integral_const_mul, R]
  rw [hVal] at h
  exact h

theorem differentiableOn_shiftWeightedComplexPole {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → ℝ} (hv : Measurable v)
    {W : Ω → ℂ} (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M)
    (k : ℕ) :
    DifferentiableOn ℂ (shiftWeightedComplexPole μ v W k) {z : ℂ | z.im ≠ 0} :=
  fun _ hz => (hasDerivAt_shiftWeightedComplexPole hv hW hM hWM k hz).differentiableAt.differentiableWithinAt

end LevyProbe
