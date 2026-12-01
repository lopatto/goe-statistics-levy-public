module

public import Gaussian.FreeSpectralCDF
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The real derivatives of the two input cumulative distributions for the interpolation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace LevyProbe

theorem continuous_freeDensity_native {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) : Continuous (freeDensity u t) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h := ((Complex.continuous_im.comp
    (continuous_stieltjesVector_freeBranchPoint (eigenvalue u) ht)).div_const Real.pi).comp
    Complex.continuous_ofReal
  have he : (fun E : ℝ => (stieltjesVector (eigenvalue u)
      (freeBranchPoint (eigenvalue u) ht (E : ℂ))).im/Real.pi) = freeDensity u t := by
    funext E
    exact im_stieltjesVector_freeBranchPoint_div_pi_eq_freeDensity hn u ht E
  exact he ▸ h

/-- The primitive on the physical real boundary differentiates to the exact
native free density. -/
theorem hasDerivAt_freeBranchCDF_real {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    HasDerivAt (fun e : ℝ => freeBranchCDF (eigenvalue u) ht (e : ℂ)) (freeDensity u t E) E := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let F := fun e : ℝ => freeBranchCDF (eigenvalue u) ht (e : ℂ)
  have hC := continuous_freeDensity_native hn u ht
  have hD := intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable E E)
    (hC.stronglyMeasurableAtFilter volume (𝓝 E)) hC.continuousAt
  have he : (fun e => (∫ x in E..e, freeDensity u t x)+F E) = F := by
    funext e
    rw [← freeBranchCDF_sub_eq_integral_freeDensity hn u ht E e]
    change F e-F E+F E=F e
    ring
  have h := hD.add_const (F E)
  rw [he] at h
  exact h

theorem continuous_semicircleDensity_native : Continuous semicircleDensity := by
  unfold semicircleDensity
  fun_prop

theorem semicircleDensity_nonneg_native (E : ℝ) : 0 ≤ semicircleDensity E := by
  unfold semicircleDensity
  positivity

theorem semicircleDensity_pos_of_abs_lt_two {E : ℝ} (hE : |E| < 2) :
    0 < semicircleDensity E := by
  unfold semicircleDensity
  rw [abs_lt] at hE
  have hp : 0 < 4-E^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hE.2) (by linarith only [hE.1] : 0 < 2+E)]
  exact div_pos (Real.sqrt_pos.mpr (hp.trans_le (le_max_left _ _))) (by positivity)

theorem integrable_semicircleDensity_native : Integrable semicircleDensity volume := by
  apply continuous_semicircleDensity_native.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
  intro x hx
  by_contra h
  have hAbs : 2 < |x| := lt_of_not_ge (fun h' => h (abs_le.mp h'))
  have hSq : 4 ≤ x^2 := by
    nlinarith only [sq_abs x,mul_nonneg (sub_nonneg.mpr hAbs.le)
      (add_nonneg (abs_nonneg x) (by norm_num : 0 ≤ (2 : ℝ)))]
  have hf : semicircleDensity x = 0 := by
    rw [semicircleDensity,max_eq_right (sub_nonpos.mpr hSq),Real.sqrt_zero,zero_div]
  exact (Function.mem_support.mp hx) hf

/-- The normalized semicircle cumulative distribution on the same full-line convention. -/
def semicircleCumulativeMass (E : ℝ) : ℝ :=
  ∫ x in Iic E, semicircleDensity x

theorem hasDerivAt_semicircleCumulativeMass (E : ℝ) :
    HasDerivAt semicircleCumulativeMass (semicircleDensity E) E := by
  have hC := continuous_semicircleDensity_native
  have hD := intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable E E)
    (hC.stronglyMeasurableAtFilter volume (𝓝 E)) hC.continuousAt
  have he : (fun e => (∫ x in E..e, semicircleDensity x)+semicircleCumulativeMass E) =
      semicircleCumulativeMass := by
    funext e
    rw [← intervalIntegral.integral_Iic_sub_Iic
      integrable_semicircleDensity_native.integrableOn integrable_semicircleDensity_native.integrableOn]
    simp only [semicircleCumulativeMass,sub_add_cancel]
  have h := hD.add_const (semicircleCumulativeMass E)
  rw [he] at h
  exact h

theorem continuous_semicircleCumulativeMass : Continuous semicircleCumulativeMass := by
  exact continuous_iff_continuousAt.mpr (fun E => (hasDerivAt_semicircleCumulativeMass E).continuousAt)

theorem monotone_semicircleCumulativeMass : Monotone semicircleCumulativeMass := by
  intro a b hab
  exact setIntegral_mono_set integrable_semicircleDensity_native.integrableOn
    (ae_of_all _ semicircleDensity_nonneg_native) (Filter.Eventually.of_forall (Iic_subset_Iic.mpr hab))

end LevyProbe
