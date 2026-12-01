module

public import Gaussian.SpectralMeasureUniformStability
import Gaussian.AffineSpectralDerivative

/-! Upper-half-plane analyticity of the scalar probability-measure free convolution. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The physical scalar transform satisfies the usual positive-height bound. -/
theorem norm_freeSpectralMeasureStieltjes_le_inv_height (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    ‖freeSpectralMeasureStieltjes μ t z‖ ≤ z.im⁻¹ := by
  let m := freeSpectralMeasureStieltjes μ t z
  let w := z+(t : ℂ)*m
  obtain ⟨hm,hM⟩ := freeSpectralMeasureStieltjes_spec μ ht hz
  have hw : z.im ≤ w.im := by
    simp only [w,Complex.add_im,Complex.im_ofReal_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht hm.le)
  change spectralMeasureStieltjes μ w = m at hM
  change ‖m‖ ≤ z.im⁻¹
  rw [← hM]
  exact (norm_spectralMeasureStieltjes_le_inv_height μ (hz.trans_le hw)).trans (inv_anti₀ hz hw)

/-- A positive height floor gives the sharp continuity bound for the
physical branch, independent of the positive convolution time. -/
theorem norm_freeSpectralMeasureStieltjes_sub_le_of_common_height
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) {z₁ z₂ : ℂ} (h₁ : a ≤ z₁.im) (h₂ : a ≤ z₂.im) :
    ‖freeSpectralMeasureStieltjes μ t z₁-freeSpectralMeasureStieltjes μ t z₂‖ ≤ ‖z₁-z₂‖/a^2 := by
  let m := freeSpectralMeasureStieltjes μ t
  let w := fun z : ℂ => z+(t : ℂ)*m z
  have hD (z : ℂ) (hz : a ≤ z.im) :
      0 < (w z).im ∧ spectralMeasureStieltjes μ (w z) = m z ∧
        (m z).im/(w z).im ≤ (a^2+t)⁻¹ := by
    have hZ := ha.trans_le hz
    obtain ⟨hm,hM⟩ := freeSpectralMeasureStieltjes_spec μ ht hZ
    have hY : (w z).im = z.im+t*(m z).im := by simp only [w,Complex.add_im,Complex.im_ofReal_mul]
    have hw : 0 < (w z).im := by rw [hY]; exact add_pos_of_pos_of_nonneg hZ (mul_nonneg ht hm.le)
    refine ⟨hw,hM,?_⟩
    have hIm : (m z).im ≤ a⁻¹ := (Complex.im_le_norm _).trans
      ((norm_freeSpectralMeasureStieltjes_le_inv_height μ ht hZ).trans (inv_anti₀ ha hz))
    have hA := mul_le_mul_of_nonneg_left hIm (sq_nonneg a)
    have hInv : a^2*a⁻¹ = a := by field_simp [ha.ne']
    rw [hInv] at hA
    rw [← one_div,div_le_div_iff₀ hw (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) ht),one_mul,hY]
    nlinarith only [hA,hz]
  obtain ⟨hw₁,hM₁,hR₁⟩ := hD z₁ h₁
  obtain ⟨hw₂,hM₂,hR₂⟩ := hD z₂ h₂
  have hA : 0 < a^2+t := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) ht
  have hW : ‖w z₁-w z₂‖ ≤ ‖z₁-z₂‖+t*‖m z₁-m z₂‖ := by
    have hEq : w z₁-w z₂ = (z₁-z₂)+(t : ℂ)*(m z₁-m z₂) := by unfold w; ring
    rw [hEq]
    simpa only [norm_mul,Complex.norm_of_nonneg ht] using norm_add_le (z₁-z₂) ((t : ℂ)*(m z₁-m z₂))
  have hCompare := norm_spectralMeasureStieltjes_sub_le_im_weights μ hw₁ hw₂
  rw [hM₁,hM₂,mul_assoc] at hCompare
  have hRoot := mul_le_mul (Real.sqrt_le_sqrt hR₁) (Real.sqrt_le_sqrt hR₂)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt (inv_nonneg.mpr hA.le)] at hRoot
  have hEnd := hCompare.trans (mul_le_mul hW hRoot (by positivity) (by positivity))
  rw [← div_eq_mul_inv,le_div_iff₀ hA] at hEnd
  change ‖m z₁-m z₂‖ ≤ _
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  nlinarith only [hEnd]

/-- The physical solution is continuous at every upper-half-plane point. -/
theorem continuousAt_freeSpectralMeasureStieltjes (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (freeSpectralMeasureStieltjes μ t) z := by
  let a := z.im/2
  have ha : 0 < a := half_pos hz
  have hNear : ∀ᶠ v : ℂ in 𝓝 z, a ≤ v.im :=
    (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds (half_lt_self hz))).mono
      (fun _ h => h.le)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  have hD : Tendsto (fun v : ℂ => ‖v-z‖/a^2) (𝓝 z) (𝓝 0) := by
    have hC : Continuous (fun v : ℂ => ‖v-z‖/a^2) := (continuous_id.sub continuous_const).norm.div_const _
    simpa only [sub_self,norm_zero,zero_div] using (hC.continuousAt (x := z)).tendsto
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hNear.mono fun _ hv => norm_freeSpectralMeasureStieltjes_sub_le_of_common_height μ ht ha hv
      (half_lt_self hz).le) hD

/-- The holomorphic derivative is the exact squared-pole quotient. -/
theorem hasDerivAt_freeSpectralMeasureStieltjes (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    let m := freeSpectralMeasureStieltjes μ t
    let w := z+(t : ℂ)*m z
    let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
    HasDerivAt m (K/(1-(t : ℂ)*K)) z := by
  intro m w K
  let W := fun u : ℂ => u+(t : ℂ)*m u
  let f := spectralCauchyKernel w
  let P := fun u : ℂ => ∫ x, spectralCauchyKernel (W u) x*f x ∂μ
  have hM (u : ℂ) (hu : 0 < u.im) :
      0 < (W u).im ∧ spectralMeasureStieltjes μ (W u) = m u := by
    obtain ⟨hIm,hFix⟩ := freeSpectralMeasureStieltjes_spec μ ht hu
    refine ⟨?_,hFix⟩
    simp only [W,Complex.add_im,Complex.im_ofReal_mul]
    exact add_pos_of_pos_of_nonneg hu (mul_nonneg ht hIm.le)
  have hw : 0 < w.im := (hM z hz).1
  have hC := continuousAt_freeSpectralMeasureStieltjes μ ht hz
  have hW : ContinuousAt W z := continuousAt_id.add (hC.const_mul _)
  have hNear : ∀ᶠ u : ℂ in 𝓝 z, w.im/2 < (W u).im :=
    (Complex.continuous_im.continuousAt.comp hW).eventually (lt_mem_nhds (half_lt_self hw))
  have hP : ContinuousAt P z := by
    refine continuousAt_of_dominated
      (bound := fun _ => (w.im/2)⁻¹*w.im⁻¹) ?_ ?_ (integrable_const _) ?_
    · exact hNear.mono fun u hu => ((continuous_spectralCauchyKernel ((half_pos hw).trans hu)).mul
        (continuous_spectralCauchyKernel hw)).aestronglyMeasurable
    · apply hNear.mono
      intro u hu
      exact ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul ((norm_spectralCauchyKernel_le_inv_height ((half_pos hw).trans hu) x).trans
          (inv_anti₀ (half_pos hw) hu.le)) (norm_spectralCauchyKernel_le_inv_height hw x)
          (norm_nonneg _) (by positivity)
    · apply ae_of_all
      intro x
      have hPole : ContinuousAt (fun u => spectralCauchyKernel (W u) x) z :=
        (continuousAt_const.sub hW).inv₀ (pole_sub_ne_zero_of_im_pos hw x)
      exact (hPole.mul continuousAt_const).tendsto
  have hPK : P z = K := by
    change (∫ x, f x*f x ∂μ) = ∫ x, (f x)^2 ∂μ
    simp only [pow_two]
  have hDen : (1 : ℂ)-(t : ℂ)*K ≠ 0 := by
    rcases eq_or_lt_of_le ht with hZero | hPos
    · simp only [← hZero,Complex.ofReal_zero,zero_mul,sub_zero]
      exact one_ne_zero
    · exact subordination_denominator_ne_zero μ hz.le hPos hw rfl (hM z hz).2.symm
  let F := fun u : ℂ => (1 : ℂ)-(t : ℂ)*P u
  have hF : ContinuousAt F z := continuousAt_const.sub (hP.const_mul _)
  have hFz : F z ≠ 0 := by simpa only [F,hPK] using hDen
  have hFNear : ∀ᶠ u in 𝓝 z, F u ≠ 0 := hF.eventually_ne hFz
  have hLimit := (hP.div hF hFz).tendsto.mono_left (nhdsWithin_le_nhds (s := ({z} : Set ℂ)ᶜ))
  change Tendsto (fun u => P u/F u) (𝓝[≠] z) (𝓝 (P z/F z)) at hLimit
  rw [hasDerivAt_iff_tendsto_slope]
  have hQuot : P z/F z = K/(1-(t : ℂ)*K) := by
    change P z/((1 : ℂ)-(t : ℂ)*P z) = _
    rw [hPK]
  rw [hQuot] at hLimit
  refine hLimit.congr' ?_
  filter_upwards [((Complex.continuous_im.continuousAt (x := z)).eventually (lt_mem_nhds hz)).filter_mono
      nhdsWithin_le_nhds,hFNear.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := ({z} : Set ℂ)ᶜ) (a := z)] with u hu hFu hNe
  have hStep₀ := spectralMeasureStieltjes_sub_eq_mul_integral_product μ (hM u hu).1 hw
  change spectralMeasureStieltjes μ (W u)-spectralMeasureStieltjes μ (W z) = (W u-W z)*P u at hStep₀
  rw [(hM u hu).2,(hM z hz).2] at hStep₀
  have hStep : (m u-m z)*F u = (u-z)*P u := by
    unfold F
    calc
      _ = (m u-m z)-(t : ℂ)*(m u-m z)*P u := by ring
      _ = (W u-W z)*P u-(t : ℂ)*(m u-m z)*P u := by rw [← hStep₀]
      _ = _ := by unfold W; ring
  have hDiff : u-z ≠ 0 := sub_ne_zero.mpr (by simpa only [mem_compl_iff,mem_singleton_iff] using hNe)
  symm
  rw [slope_def_module,smul_eq_mul,eq_div_iff hFu,mul_assoc,hStep,
    ← mul_assoc,inv_mul_cancel₀ hDiff,one_mul]

end LevyProbe
