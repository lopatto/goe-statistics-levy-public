module

public import Gaussian.TimeFreeCDFDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! Quantitative variance-time transport of the physical free cumulative mass. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The fixed-energy time derivative of the positive-height free CDF is
`Re m * Im m / π`. Bounds on that flux persist for the actual boundary CDF. -/
theorem abs_freeBranchCDF_time_sub_le_of_stieltjes_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) {s t E H M B : ℝ} (hs : 0 < s) (hst : s ≤ t) (hH : 0 < H)
    (hM : 0 ≤ M)
    (hBounds : ∀ u ∈ Icc s t, ∀ η ∈ Ioc 0 H,
      let m := timeFreeStieltjes v (fun _ => (E : ℂ)+(η : ℂ)*Complex.I) u
      ‖m‖ ≤ M ∧ m.im ≤ B) :
    |freeBranchCDF v (hs.trans_le hst) (E : ℂ)-freeBranchCDF v hs (E : ℂ)| ≤ (M*B/Real.pi)*(t-s) := by
  have ht : 0 < t := hs.trans_le hst
  have hPos (η : ℝ) (hη : η ∈ Ioc 0 H) :
      |freeBranchCDF v ht ((E : ℂ)+(η : ℂ)*Complex.I)-
          freeBranchCDF v hs ((E : ℂ)+(η : ℂ)*Complex.I)| ≤ (M*B/Real.pi)*(t-s) := by
    let z : ℝ → ℂ := fun _ => (E : ℂ)+(η : ℂ)*Complex.I
    let m := timeFreeStieltjes v z
    let f' (u : ℝ) := (m u).re*(m u).im/Real.pi
    have hD (u : ℝ) (hu : u ∈ Icc s t) :
        HasDerivWithinAt (timeFreeCDF v z) (f' u) (Icc s t) u := by
      simpa only [z, m, f', zero_add] using
        (hasDerivAt_timeFreeCDF_energyPath v (fun _ => E)
          (hs.trans_le hu.1) hη.1 (hasDerivAt_const u E)).hasDerivWithinAt (s := Icc s t)
    have hDNorm (u : ℝ) (hu : u ∈ Icc s t) : ‖f' u‖ ≤ M*B/Real.pi := by
      have hz : 0 < (z u).im := by simpa [z, Complex.mul_im] using hη.1
      have hIm := timeFreeStieltjes_im_nonneg v z (t := u) hz
      have hb := hBounds u hu η hη
      change ‖m u‖ ≤ M ∧ (m u).im ≤ B at hb
      rw [Real.norm_eq_abs]
      dsimp only [f']
      rw [abs_div, abs_mul, abs_of_nonneg hIm, abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right
        (mul_le_mul ((Complex.abs_re_le_norm _).trans hb.1) hb.2 hIm hM) Real.pi_pos.le
    have h := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hD hDNorm
      (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
    rw [timeFreeCDF_eq_freeBranchCDF v z ht, timeFreeCDF_eq_freeBranchCDF v z hs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at h
    exact h
  have hLimit (u : ℝ) (hu : 0 < u) :
      Tendsto (fun η : ℝ => freeBranchCDF v hu ((E : ℂ)+(η : ℂ)*Complex.I))
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (freeBranchCDF v hu (E : ℂ))) := by
    have hC : Continuous (fun η : ℝ => (E : ℂ)+(η : ℂ)*Complex.I) := by fun_prop
    have hc : Continuous (fun η : ℝ => freeBranchCDF v hu ((E : ℂ)+(η : ℂ)*Complex.I)) :=
      (continuous_freeBranchCDF v hu).comp hC
    have he : ContinuousWithinAt (fun η : ℝ => freeBranchCDF v hu ((E : ℂ)+(η : ℂ)*Complex.I))
        (Ioi (0 : ℝ)) 0 := hc.continuousAt.continuousWithinAt
    simpa only [ContinuousWithinAt, Complex.ofReal_zero, zero_mul, add_zero] using he
  let _ : NeBot (𝓝[Ioi (0 : ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
  apply le_of_tendsto (((hLimit t ht).sub (hLimit s hs)).abs)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds hH)] with η hη hηH
  exact hPos η ⟨hη, hηH.le⟩

end LevyProbe
