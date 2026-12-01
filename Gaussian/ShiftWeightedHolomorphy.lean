module

public import Gaussian.DeformedShiftNativeDerivativeBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Expected nonreal resolvent-type functions remain holomorphic under
integrable weights. Measurability of the derivative uses horizontal secants. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace LevyProbe

/-- A nonreal spectral derivative is measurable in the sample if its
horizontal sections are measurable and the sample derivatives exist. -/
theorem measurable_deriv_nonreal_of_sections
    {Ω : Type*} [MeasurableSpace Ω] {F : ℂ → Ω → ℂ}
    (hm : ∀ z : ℂ, z.im ≠ 0 → Measurable (F z))
    (hF : ∀ (w : Ω) (z : ℂ), z.im ≠ 0 → DifferentiableAt ℂ (fun q => F q w) z)
    {z : ℂ} (hz : z.im ≠ 0) :
    Measurable (fun w => deriv (fun q => F q w) z) := by
  let h (n : ℕ) : ℂ := Complex.ofReal (1/((n : ℝ)+1))
  have hh₀ : Tendsto h atTop (𝓝 0) := by
    have h' : Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h₀ := (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.comp h'
    change Tendsto h atTop (𝓝 (Complex.ofReal 0)) at h₀
    simpa only [Complex.ofReal_zero] using h₀
  have hne (n : ℕ) : h n ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hh : Tendsto h atTop (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hh₀,Eventually.of_forall fun n => hne n⟩
  let H (n : ℕ) (w : Ω) := (h n)⁻¹*(F (z+h n) w-F z w)
  refine measurable_of_tendsto_metrizable (f := H) (fun n => ?_) (tendsto_pi_nhds.2 fun w => ?_)
  · have hIm : (z+h n).im ≠ 0 := by simpa only [h,Complex.add_im,Complex.ofReal_im,add_zero] using hz
    exact ((hm (z+h n) hIm).sub (hm z hz)).const_mul _
  · have h' := ((hF w z hz).hasDerivAt.tendsto_slope_zero).comp hh
    change Tendsto (fun n => (h n)⁻¹ • (F (z+h n) w-F z w)) atTop
      (𝓝 (deriv (fun q => F q w) z)) at h'
    simpa only [H,smul_eq_mul] using h'

private theorem norm_deriv_le_of_nonreal_inverse_height_pow
    {G : ℂ → ℂ} (hG : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℂ G z)
    (k : ℕ) {C : ℝ} (hC : 0 ≤ C) (hGc : ∀ z : ℂ, z.im ≠ 0 → ‖G z‖ ≤ C/|z.im|^k)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖deriv G z‖ ≤ (C/(|z.im|/2)^k)/(|z.im|/2) := by
  let r := |z.im|/2
  have hr : 0 < r := half_pos (abs_pos.mpr hz)
  have hne (v : ℂ) (hv : v ∈ Metric.closedBall z r) : v.im ≠ 0 :=
    abs_pos.mp (hr.trans_le (half_abs_im_le_of_mem_closedBall hv))
  have hd : DifferentiableOn ℂ G (Metric.closedBall z r) :=
    fun v hv => (hG v (hne v hv)).differentiableWithinAt
  have hD : DiffContOnCl ℂ G (Metric.ball z r) := by
    refine ⟨hd.mono Metric.ball_subset_closedBall,?_⟩
    rw [closure_ball z hr.ne']
    exact hd.continuousOn
  have hB (v : ℂ) (hv : v ∈ Metric.sphere z r) : ‖G v‖ ≤ C/r^k := by
    have hv' := Metric.sphere_subset_closedBall hv
    exact (hGc v (hne v hv')).trans (div_le_div_of_nonneg_left hC (pow_pos hr _)
      (pow_le_pow_left₀ hr.le (half_abs_im_le_of_mem_closedBall hv') k))
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hD hB

/-- Differentiation under an integrable sample weight for any fixed
inverse-height power. The derivative is the expectation of the actual
spectral derivative with the same weight. -/
theorem hasDerivAt_integral_mul_nonreal_of_integrable_weight_pow
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℂ} (hW : Measurable W) (hWI : Integrable W μ)
    {F : ℂ → Ω → ℂ}
    (hm : ∀ z : ℂ, z.im ≠ 0 → Measurable (F z))
    (hF : ∀ (w : Ω) (z : ℂ), z.im ≠ 0 → DifferentiableAt ℂ (fun q => F q w) z)
    (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hCap : ∀ (w : Ω) (z : ℂ), z.im ≠ 0 → ‖F z w‖ ≤ C/|z.im|^k)
    {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (fun q => ∫ w, W w*F q w ∂μ)
      (∫ w, W w*deriv (fun v => F v w) z ∂μ) z := by
  let ε := |z.im|/2
  let S := {q : ℂ | ε < |q.im|}
  let H (q : ℂ) (w : Ω) := W w*F q w
  let D (q : ℂ) (w : Ω) := W w*deriv (fun v => F v w) q
  let B := (C/(ε/2)^k)/(ε/2)
  have hε : 0 < ε := half_pos (abs_pos.mpr hz)
  have hS : S ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds
    (show z ∈ S from half_lt_self (abs_pos.mpr hz))
  have hne (q : ℂ) (hq : q ∈ S) : q.im ≠ 0 := abs_pos.mp (hε.trans hq)
  have hHI : Integrable (H z) μ :=
    hWI.mul_bdd (hm z hz).aestronglyMeasurable (ae_of_all _ fun w => hCap w z hz)
  have hDm : AEStronglyMeasurable (D z) μ :=
    (hW.mul (measurable_deriv_nonreal_of_sections hm hF hz)).aestronglyMeasurable
  have hJ : ∀ᵐ w ∂μ, ∀ q ∈ S, ‖D q w‖ ≤ B*‖W w‖ :=
    ae_of_all _ fun w q hq => by
      unfold D
      rw [norm_mul,mul_comm B]
      refine mul_le_mul_of_nonneg_left ((norm_deriv_le_of_nonreal_inverse_height_pow (hF w)
        k hC (hCap w) (hne q hq)).trans ?_) (norm_nonneg _)
      have he : ε/2 ≤ |q.im|/2 := div_le_div_of_nonneg_right hq.le (by norm_num)
      exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hC (pow_pos (half_pos hε) _)
        (pow_le_pow_left₀ (half_pos hε).le he k)) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (half_pos hε) he)
  have hDer : ∀ᵐ w ∂μ, ∀ q ∈ S, HasDerivAt (fun v => H v w) (D q w) q :=
    ae_of_all _ fun w q hq => ((hF w q (hne q hq)).hasDerivAt).const_mul (W w)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := H) (F' := D) (μ := μ)
    hS ((show ∀ᶠ q in 𝓝 z, q ∈ S from hS).mono
      fun q hq => (hW.mul (hm q (hne q hq))).aestronglyMeasurable)
    hHI hDm hJ (hWI.norm.const_mul B) hDer).2

/-- An integrable complex weight preserves holomorphy of a sample
resolvent-type function with its uniform inverse-height bound. -/
theorem differentiableOn_integral_mul_nonreal_of_integrable_weight
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℂ} (hW : Measurable W) (hWI : Integrable W μ)
    {F : ℂ → Ω → ℂ}
    (hm : ∀ z : ℂ, z.im ≠ 0 → Measurable (F z))
    (hF : ∀ (w : Ω) (z : ℂ), z.im ≠ 0 → DifferentiableAt ℂ (fun q => F q w) z)
    {C : ℝ} (hC : 0 ≤ C)
    (hCap : ∀ (w : Ω) (z : ℂ), z.im ≠ 0 → ‖F z w‖ ≤ C/|z.im|) :
    DifferentiableOn ℂ (fun z => ∫ w, W w*F z w ∂μ) {z : ℂ | z.im ≠ 0} := by
  intro z hz
  exact (hasDerivAt_integral_mul_nonreal_of_integrable_weight_pow hW hWI hm hF 1 hC
    (by simpa only [pow_one] using hCap) hz).differentiableAt.differentiableWithinAt

end LevyProbe
