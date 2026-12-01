module

public import Gaussian.AffineLogArgumentDerivative

/-! The logarithmic cumulative has its correct real-axis limit under transport. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- Approaching a real energy through positive internal heights gives
the correct imaginary logarithm, including on the negative real half-axis. -/
theorem tendsto_integral_affineLogArgument_at_real
    {X Y : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {l : Filter Y} [l.IsCountablyGenerated] {a : Y → ℝ} {w : Y → ℂ} {a₀ E : ℝ}
    (hA : Tendsto a l (𝓝 a₀)) (hW : Tendsto w l (𝓝 (E : ℂ)))
    (hHeight : ∀ᶠ y in l, 0 < (w y).im)
    (hNoAtom : ∀ᵐ x ∂μ, affineSpectralPosition base speed a₀ x ≠ E) :
    Tendsto (fun y => ∫ x, affineLogArgument base speed (a y) (w y) x ∂μ) l
      (𝓝 (∫ x, affineLogArgument base speed a₀ (E : ℂ) x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => Real.pi)
  · exact Eventually.of_forall fun y =>
      (measurable_affineLogArgument hBase hSpeed (a y) (w y)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,affineLogArgument,Complex.log_im]
      exact Complex.abs_arg_le_pi _
  · exact integrable_const _
  · apply hNoAtom.mono
    intro x hx
    let z := fun y => w y-(affineSpectralPosition base speed (a y) x : ℂ)
    let z₀ := (E : ℂ)-(affineSpectralPosition base speed a₀ x : ℂ)
    have hN : z₀ ≠ 0 := by
      intro he
      have h := congrArg Complex.re he
      rw [Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,Complex.zero_re] at h
      exact hx (sub_eq_zero.mp h).symm
    have hZ₀ : 0 ≤ z₀.im := by
      simp only [z₀,Complex.sub_im,Complex.ofReal_im,sub_zero,le_refl]
    have hP : Continuous (fun b : ℝ => (affineSpectralPosition base speed b x : ℂ)) := by
      apply Complex.continuous_ofReal.comp
      unfold affineSpectralPosition
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hZ : Tendsto z l (𝓝 z₀) :=
      hW.sub ((hP.continuousAt (x := a₀)).tendsto.comp hA)
    have hFrac : ContinuousAt (fun q : ℂ => q.re/‖q‖) z₀ :=
      Complex.continuous_re.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hN)
    have hLim : Tendsto (fun y => Real.arccos ((z y).re/‖z y‖)) l
        (𝓝 (Real.arccos (z₀.re/‖z₀‖))) :=
      Real.continuous_arccos.continuousAt.tendsto.comp (hFrac.tendsto.comp hZ)
    rw [← Complex.arg_of_im_nonneg_of_ne_zero hZ₀ hN] at hLim
    change Tendsto (fun y => (Complex.log (z y)).im) l (𝓝 ((Complex.log z₀).im))
    rw [Complex.log_im]
    apply hLim.congr'
    exact hHeight.mono fun y hy => by
      have hP : 0 < (z y).im := by
        simpa only [z,Complex.sub_im,Complex.ofReal_im,sub_zero] using hy
      change Real.arccos ((z y).re/‖z y‖) = (Complex.log (z y)).im
      rw [Complex.log_im,Complex.arg_of_im_pos hP]

end LevyProbe
