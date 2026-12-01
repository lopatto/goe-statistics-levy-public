module

public import Gaussian.SpectralTransportMeasurability

/-! The exact Stieltjes transform under a positive affine real spectral map. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- Positive compression and centering of the whole measure multiplies its
Stieltjes transform by the reciprocal energy scale. -/
theorem spectralMeasureStieltjes_map_energy_affine (μ : Measure ℝ) {a : ℝ} (ha : 0 < a)
    (E : ℝ) {z : ℂ} (hz : 0 < z.im) :
    spectralMeasureStieltjes (μ.map (fun x : ℝ => a*(x-E))) ((a:ℂ)*(z-(E:ℂ))) =
      (a:ℂ)⁻¹*spectralMeasureStieltjes μ z := by
  let A (x : ℝ) := a*(x-E)
  let w := (a:ℂ)*(z-(E:ℂ))
  have hA : Measurable A := (measurable_id.sub_const E).const_mul a
  have hw : 0 < w.im := by
    rw [show w.im = a*z.im by simp [w,Complex.im_ofReal_mul,Complex.sub_im]]
    exact mul_pos ha hz
  change spectralMeasureStieltjes (μ.map A) w = _
  rw [spectralMeasureStieltjes_map_eq_integral_transport μ hA hw]
  unfold spectralMeasureStieltjes
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (((A x:ℝ):ℂ)-w)⁻¹ = (a:ℂ)⁻¹*(((x:ℂ)-z)⁻¹)
  rw [show ((A x:ℝ):ℂ)-w = (a:ℂ)*((x:ℂ)-z) by
    dsimp [A,w]
    push_cast
    ring,mul_inv_rev,mul_comm]

/-- An affine change of physical coordinates with energy scale (a)
and physical clock (at) sends the subordination argument to the
identical physical variance-time argument before affine observation. -/
theorem affine_subordination_argument (a E t : ℝ) (z m : ℂ) :
    (a:ℂ)*(z-(E:ℂ))+((a*t:ℝ):ℂ)*m =
      (a:ℂ)*(z+(t:ℂ)*m-(E:ℂ)) := by
  push_cast
  ring

end LevyProbe
