module

public import Gaussian.ShiftHelfferPoleMass
public import Gaussian.ShiftHelfferTwoPoles
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded

/-! Absolute joint integrability of the variance's two-resolvent kernel. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- Two measurable real spectral parameters can be integrated together with
the Helffer–Sjöstrand kernel. The majorant controls coincident poles as well. -/
theorem integrable_helfferDbarTwice_mul_two_scalarResolvents_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Integrable (fun p : (ℝ × ℝ) × Ω => helfferDbarTwice f χ p.1.1 p.1.2 *
      (helfferScalarResolvent (a p.2) p.1.1 p.1.2 *
        helfferScalarResolvent (b p.2) p.1.1 p.1.2)) (volume.prod μ) := by
  let J₁ (p : (ℝ × ℝ) × Ω) := heightWeightedScalarPoleSquare χ (a p.2) p.1
  let J₂ (p : (ℝ × ℝ) × Ω) := heightWeightedScalarPoleSquare χ (b p.2) p.1
  let B (p : ℝ × ℝ) := helfferDbarTwiceMajorant f χ e p.1 p.2
  let D (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  let R₁ (p : (ℝ × ℝ) × Ω) := helfferScalarResolvent (a p.2) p.1.1 p.1.2
  let R₂ (p : (ℝ × ℝ) × Ω) := helfferScalarResolvent (b p.2) p.1.1 p.1.2
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hf'' : Continuous (deriv (deriv f)) := hf'.continuous_deriv_one
  have hχ' : Continuous (deriv χ) := hχ.continuous_deriv_one
  obtain ⟨C, hC⟩ := hfs.deriv.deriv.exists_bound_of_continuous hf''
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hχI : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχs
  have hJ₁ : Integrable J₁ (volume.prod μ) :=
    integrable_heightWeightedScalarPoleSquare_of_measurable hχ.continuous.measurable hχI ha
  have hJ₂ : Integrable J₂ (volume.prod μ) :=
    integrable_heightWeightedScalarPoleSquare_of_measurable hχ.continuous.measurable hχI hb
  have hB : Integrable B := integrable_helfferDbarTwiceMajorant hf hχ hfs hχs e
  have hBI : Integrable (fun p : (ℝ × ℝ) × Ω => e⁻¹ * B p.1) (volume.prod μ) :=
    (hB.const_mul _).comp_fst μ
  have hI : Integrable (fun p => C * (J₁ p + J₂ p) + e⁻¹ * B p.1) (volume.prod μ) :=
    ((hJ₁.add hJ₂).const_mul _).add hBI
  have hM : Measurable (fun p => D p.1 * (R₁ p * R₂ p)) := by
    have := hf.continuous
    have := hf'.continuous
    have := hχ.continuous
    unfold D R₁ R₂ helfferDbarTwice helfferScalarResolvent
    fun_prop
  refine hI.mono' hM.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have hB₀ : 0 ≤ B p.1 := by unfold B helfferDbarTwiceMajorant; positivity
  have hJ₀ : 0 ≤ J₁ p + J₂ p := by unfold J₁ J₂ heightWeightedScalarPoleSquare; positivity
  by_cases hp : |p.1.2| < e
  · have hχ'₀ : deriv χ p.1.2 = 0 := deriv_helfferCutoff_eq_zero hflat hp
    have hQuad : ‖R₁ p‖ * ‖R₂ p‖ ≤ ‖R₁ p‖^2 + ‖R₂ p‖^2 := by
      nlinarith only [sq_nonneg (‖R₁ p‖-‖R₂ p‖), sq_nonneg ‖R₁ p‖, sq_nonneg ‖R₂ p‖]
    calc
      _ = (|p.1.2| * |χ p.1.2|) * (|deriv (deriv f) p.1.1| * (‖R₁ p‖*‖R₂ p‖)) := by
        simp only [D, helfferDbarTwice, hχ'₀, Complex.ofReal_zero, mul_zero, add_zero,
          norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
        ring
      _ ≤ (|p.1.2| * |χ p.1.2|) * (C * (‖R₁ p‖^2+‖R₂ p‖^2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (by simpa only [Real.norm_eq_abs] using hC p.1.1)
            hQuad (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC₀) (by positivity)
      _ = C * (J₁ p + J₂ p) := by
        dsimp only [J₁,J₂,R₁,R₂,heightWeightedScalarPoleSquare]
        ring
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr he.le) hB₀)
  · have he' : e ≤ |p.1.2| := le_of_not_gt hp
    have hp₀ : p.1.2 ≠ 0 := abs_pos.mp (he.trans_le he')
    have hR₂ : ‖R₂ p‖ ≤ e⁻¹ :=
      (norm_helfferScalarResolvent_le_inv_height (b p.2) p.1.1 hp₀).trans (inv_anti₀ he he')
    have hDR₁ : ‖D p.1 * R₁ p‖ ≤ B p.1 :=
      norm_helfferDbarTwice_mul_resolvent_le he
        (fun y hy => deriv_helfferCutoff_eq_zero hflat hy) (a p.2) p.1.1 p.1.2
    calc
      _ = ‖D p.1 * R₁ p‖ * ‖R₂ p‖ := by rw [← mul_assoc, norm_mul]
      _ ≤ B p.1 * e⁻¹ := mul_le_mul hDR₁ hR₂ (norm_nonneg _) hB₀
      _ = e⁻¹ * B p.1 := mul_comm _ _
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hC₀ hJ₀)

end LevyProbe
