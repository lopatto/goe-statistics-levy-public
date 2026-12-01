module

public import Comparison.ConditionalGaussianParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Gaussian integration by parts for the complex observables in the shift CLT. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- Integration by parts in one Gaussian coordinate of a finite product, for a
complex-valued observable and an independent auxiliary variable. -/
theorem integral_mul_gaussian_coordinate_complex {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (k : ι) {v : NNReal}
    (hν : ν k = gaussianReal 0 v) (hv : v ≠ 0) {f f' : Ω × (ι → ℝ) → ℂ}
    (hf : Measurable f) (hf' : Measurable f') {C C' : ℝ}
    (hC : ∀ p, ‖f p‖ ≤ C) (hC' : ∀ p, ‖f' p‖ ≤ C')
    (hderiv : ∀ x w t, HasDerivAt (fun s => f (x, Function.update w k s))
      (f' (x, Function.update w k t)) t) :
    (∫ p, (p.2 k : ℂ) * f p ∂(μ.prod (Measure.pi ν))) =
      ((v : ℝ) : ℂ) * ∫ p, f' p ∂(μ.prod (Measure.pi ν)) := by
  let M := μ.prod (Measure.pi ν)
  let g (p : Ω × (ι → ℝ)) : ℂ := (p.2 k : ℂ) * f p
  have hk : Integrable (id : ℝ → ℝ) (ν k) := by
    rw [hν]
    exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hkπ : Integrable (fun w : ι → ℝ => w k) (Measure.pi ν) :=
    (measurePreserving_eval (μ := ν) k).integrable_comp_of_integrable hk
  have hkM : Integrable (fun p : Ω × (ι → ℝ) => p.2 k) M := hkπ.comp_snd μ
  have hkm : Measurable (fun p : Ω × (ι → ℝ) => p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have hg : Integrable g M := by
    refine (hkM.norm.mul_const C).mono'
      ((Complex.continuous_ofReal.measurable.comp hkm).mul hf).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    change ‖(p.2 k : ℂ) * f p‖ ≤ ‖p.2 k‖ * C
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hC p) (norm_nonneg _)
  have hf'I : Integrable f' M :=
    (integrable_const C').mono' hf'.aestronglyMeasurable (ae_of_all _ hC')
  have hre := integral_mul_gaussian_coordinate μ ν k hν hv
    (Complex.continuous_re.measurable.comp hf) (Complex.continuous_re.measurable.comp hf')
    (fun p => (Complex.abs_re_le_norm _).trans (hC p))
    (fun p => (Complex.abs_re_le_norm _).trans (hC' p))
    (fun x w t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hderiv x w t))
  have him := integral_mul_gaussian_coordinate μ ν k hν hv
    (Complex.continuous_im.measurable.comp hf) (Complex.continuous_im.measurable.comp hf')
    (fun p => (Complex.abs_im_le_norm _).trans (hC p))
    (fun p => (Complex.abs_im_le_norm _).trans (hC' p))
    (fun x w t => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hderiv x w t))
  change (∫ p, g p ∂M) = _
  apply Complex.ext
  · rw [← show (∫ p, (g p).re ∂M) = (∫ p, g p ∂M).re from integral_re hg,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← show (∫ p, (f' p).re ∂M) = (∫ p, f' p ∂M).re from integral_re hf'I]
    simpa only [g, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Function.comp_def, M] using hre
  · rw [← show (∫ p, (g p).im ∂M) = (∫ p, g p ∂M).im from integral_im hg,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ← show (∫ p, (f' p).im ∂M) = (∫ p, f' p ∂M).im from integral_im hf'I]
    simpa only [g, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Function.comp_def, M] using him

/-- The complex Stein identity on the actual normalized GOE upper-coordinate
law, retaining the variance of the chosen coordinate. -/
theorem integral_mul_goe_coordinate_complex {n : ℕ} (hn : 0 < n) (k : UpperIndex n)
    {f f' : UpperEntries n → ℂ} (hf : Measurable f) (hf' : Measurable f')
    {C C' : ℝ} (hC : ∀ w, ‖f w‖ ≤ C) (hC' : ∀ w, ‖f' w‖ ≤ C')
    (hderiv : ∀ w t, HasDerivAt (fun s => f (Function.update w k s))
      (f' (Function.update w k t)) t) :
    (∫ w, (w k : ℂ) * f w ∂goe n) =
      ((goeCoordinateVariance k : ℝ) : ℂ) * ∫ w, f' w ∂goe n := by
  let μ : Measure ℝ := gaussianReal 0 1
  let ν (l : UpperIndex n) := gaussianReal 0 (goeCoordinateVariance l)
  let _ : ∀ l, IsProbabilityMeasure (ν l) := fun _ => by dsimp [ν]; infer_instance
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvar : goeCoordinateVariance k ≠ 0 := by
    apply NNReal.coe_ne_zero.mp
    change ((if k.1.1 = k.1.2 then (2 : ℝ) else 1) / (n : ℝ)) ≠ 0
    split <;> positivity
  have hπ : Measure.pi ν = goe n := rfl
  have hsnd : MeasurePreserving Prod.snd (μ.prod (Measure.pi ν)) (goe n) := by
    rw [← hπ]
    exact measurePreserving_snd
  have h := integral_mul_gaussian_coordinate_complex μ ν k rfl hvar
    (hf.comp measurable_snd) (hf'.comp measurable_snd)
    (fun p => hC p.2) (fun p => hC' p.2) (fun _ w t => hderiv w t)
  have hleft : (∫ p : ℝ × UpperEntries n, (p.2 k : ℂ) * f p.2 ∂(μ.prod (Measure.pi ν))) =
      ∫ w, (w k : ℂ) * f w ∂goe n := by
    have hm : Measurable (fun w : UpperEntries n => (w k : ℂ) * f w) :=
      (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply k)).mul hf
    simpa only [hsnd.map_eq] using
      (integral_map (μ := μ.prod (Measure.pi ν)) hsnd.measurable.aemeasurable
        hm.aestronglyMeasurable).symm
  have hright : (∫ p : ℝ × UpperEntries n, f' p.2 ∂(μ.prod (Measure.pi ν))) =
      ∫ w, f' w ∂goe n := by
    simpa only [hsnd.map_eq] using
      (integral_map (μ := μ.prod (Measure.pi ν)) hsnd.measurable.aemeasurable
        hf'.aestronglyMeasurable).symm
  simp only [Function.comp_def] at h
  rw [hleft, hright] at h
  exact h

end LevyProbe
