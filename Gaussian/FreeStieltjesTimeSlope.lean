module

public import Gaussian.TimeFreeCharacteristicDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! Variance-time regularity of the physical transform from the characteristic slope. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- At a fixed positive-height spectral parameter, the time derivative of
the Stieltjes transform is the characteristic speed times its pole-square average. -/
theorem hasDerivAt_timeFreeStieltjes_const_of_poles {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) {z : ℂ} (hz : 0 < z.im) {s : ℝ} (hs : 0 < s) :
    let w := timeFreeCharacteristic v (fun _ => z)
    let m := timeFreeStieltjes v (fun _ => z)
    let K := inversePoleProductAverage v (w s) (w s)
    HasDerivAt m ((m s/(1-(s : ℂ)*K))*K) s := by
  intro w m K
  let Z : ℝ → ℂ := fun _ => z
  have hWD : HasDerivAt w (m s/(1-(s : ℂ)*K)) s := by
    simpa only [zero_add] using hasDerivAt_timeFreeCharacteristic_fixedHeight v Z hs hz
      (fun _ => rfl) (hasDerivAt_const s z)
  have hIm (u : ℝ) : 0 < (w u).im := timeFreeCharacteristic_im_pos v Z (t := u) hz
  let k (u : ℝ) := inversePoleProductAverage v (w u) (w s)
  have hk : ContinuousAt k s :=
    (continuousAt_inversePoleProductAverage_left v (hIm s) (w s)).comp hWD.continuousAt
  have hkLim : Tendsto k (𝓝[≠] s) (𝓝 K) := hk.tendsto.mono_left nhdsWithin_le_nhds
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (hWD.tendsto_slope.mul hkLim).congr'
  filter_upwards with u
  have hPole : m u-m s = (w u-w s)*k u :=
    stieltjesVector_sub_eq_mul_inversePoleProductAverage v (hIm u) (hIm s)
  simp only [slope_def_module, hPole, smul_mul_assoc]

/-- On a positive variance-time interval where the physical slope has a
positive real part and the transform is uniformly bounded, the transform
has a time modulus with one inverse power of the starting time. -/
theorem norm_timeFreeStieltjes_sub_le_of_characteristicSlope {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) {z : ℂ} (hz : 0 < z.im) {s t b M : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hb : 0 < b) (hM : 0 ≤ M)
    (hBounds : ∀ u ∈ Icc s t,
      let w := timeFreeCharacteristic v (fun _ => z) u
      let m := timeFreeStieltjes v (fun _ => z) u
      ‖m‖ ≤ M ∧ b ≤ ((1 : ℂ)-(u : ℂ)*inversePoleProductAverage v w w).re) :
    ‖timeFreeStieltjes v (fun _ => z) t-timeFreeStieltjes v (fun _ => z) s‖ ≤ (M/(b*s))*(t-s) := by
  let w := timeFreeCharacteristic v (fun _ => z)
  let m := timeFreeStieltjes v (fun _ => z)
  let K (u : ℝ) := inversePoleProductAverage v (w u) (w u)
  let D (u : ℝ) := (1 : ℂ)-(u : ℂ)*K u
  let m' (u : ℝ) := (m u/D u)*K u
  have hD (u : ℝ) (hu : u ∈ Icc s t) : HasDerivWithinAt m (m' u) (Icc s t) u :=
    (hasDerivAt_timeFreeStieltjes_const_of_poles v hz (hs.trans_le hu.1)).hasDerivWithinAt
  have hDNorm (u : ℝ) (hu : u ∈ Icc s t) : ‖m' u‖ ≤ M/(b*s) := by
    have hu₀ := hs.trans_le hu.1
    have hw : 0 < (w u).im := timeFreeCharacteristic_im_pos v (fun _ => z) (t := u) hz
    have hIm : (w u).im = z.im+u*(m u).im := by
      have h := congrArg Complex.im
        (timeFreeCharacteristic_eq_z_add_mul v (fun _ => z) hu₀.le hz.le)
      simpa only [Complex.add_im, Complex.im_ofReal_mul] using h
    have hRatio : (m u).im/(w u).im ≤ 1/u := by
      apply (div_le_div_iff₀ hw hu₀).mpr
      rw [hIm, one_mul]
      linarith only [hz]
    have hPole : ‖K u‖ ≤ 1/u :=
      (norm_inversePoleProductAverage_self_le_im_ratio v hw).trans hRatio
    have hbNorm : b ≤ ‖D u‖ := (hBounds u hu).2.trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hSpeed : ‖m u/D u‖ ≤ M/b := by
      rw [norm_div]
      exact (div_le_div_of_nonneg_right (hBounds u hu).1 (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left hM hb hbNorm)
    calc
      _ ≤ (M/b)*(1/u) := by
        dsimp only [m']
        rw [norm_mul]
        exact mul_le_mul hSpeed hPole (norm_nonneg _) (div_nonneg hM hb.le)
      _ ≤ (M/b)*(1/s) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hs hu.1) (div_nonneg hM hb.le)
      _ = _ := by simp only [div_eq_mul_inv, mul_inv, mul_assoc, one_mul]
  have h := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hD hDNorm
    (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  simpa only [m, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using h

end LevyProbe
