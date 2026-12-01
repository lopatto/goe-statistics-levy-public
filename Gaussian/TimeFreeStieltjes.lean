module

public import Gaussian.FreeCauchyPrimitive
import Gaussian.CharacteristicVariation

/-! Continuity of the physical branch when both time and energy vary. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The physical characteristic along a spectral path and a varying
variance time. At nonpositive time it is the original spectral path. -/
def timeFreeCharacteristic (v : ι → ℝ) (z : ℝ → ℂ) (t : ℝ) : ℂ :=
  if ht : 0 < t then freeBranchPoint v ht (z t) else z t

/-- The finite Stieltjes transform at the time-dependent characteristic. -/
def timeFreeStieltjes (v : ι → ℝ) (z : ℝ → ℂ) (t : ℝ) : ℂ :=
  stieltjesVector v (timeFreeCharacteristic v z t)

theorem timeFreeCharacteristic_eq_z_add_mul (v : ι → ℝ) (z : ℝ → ℂ)
    {t : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ (z t).im) :
    timeFreeCharacteristic v z t = z t+(t : ℂ)*timeFreeStieltjes v z t := by
  rcases eq_or_lt_of_le ht with he | hpos
  · subst t
    simp [timeFreeCharacteristic]
  · unfold timeFreeStieltjes
    rw [timeFreeCharacteristic,dif_pos hpos]
    have h := characteristic_freeBranchPoint v hpos hz
    unfold characteristic at h
    exact sub_eq_iff_eq_add.mp h

theorem timeFreeCharacteristic_im_pos (v : ι → ℝ) (z : ℝ → ℂ)
    {t : ℝ} (hz : 0 < (z t).im) : 0 < (timeFreeCharacteristic v z t).im := by
  by_cases ht : 0 < t
  · rw [timeFreeCharacteristic,dif_pos ht]
    exact freeBranchPoint_im_pos v ht hz
  · simpa only [timeFreeCharacteristic,dif_neg ht] using hz

theorem timeFreeStieltjes_im_nonneg (v : ι → ℝ) (z : ℝ → ℂ)
    {t : ℝ} (hz : 0 < (z t).im) : 0 ≤ (timeFreeStieltjes v z t).im := by
  unfold timeFreeStieltjes
  rw [stieltjesVector_im]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ => div_nonneg (timeFreeCharacteristic_im_pos v z hz).le
      (Complex.normSq_nonneg _))

theorem timeFreeCharacteristic_im_ge (v : ι → ℝ) (z : ℝ → ℂ)
    {t : ℝ} (ht : 0 ≤ t) (hz : 0 < (z t).im) :
    (z t).im ≤ (timeFreeCharacteristic v z t).im := by
  rw [timeFreeCharacteristic_eq_z_add_mul v z ht hz.le,Complex.add_im,Complex.im_ofReal_mul]
  exact le_add_of_nonneg_right (mul_nonneg ht (timeFreeStieltjes_im_nonneg v z hz))

theorem norm_timeFreeStieltjes_le_invHeight (v : ι → ℝ) (z : ℝ → ℂ)
    {t : ℝ} (ht : 0 ≤ t) (hz : 0 < (z t).im) :
    ‖timeFreeStieltjes v z t‖ ≤ (z t).im⁻¹ :=
  (stieltjesVector_norm_le v (timeFreeCharacteristic_im_pos v z hz)).trans
    (inv_anti₀ hz (timeFreeCharacteristic_im_ge v z ht hz))

/-- The time-dependent Stieltjes transform is continuous along a continuous
energy path of fixed positive height at every positive time. -/
theorem continuousAt_timeFreeStieltjes_fixedHeight (v : ι → ℝ) (z : ℝ → ℂ)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (hz : ∀ t, (z t).im = η)
    (hzCont : ContinuousAt z s) :
    ContinuousAt (timeFreeStieltjes v z) s := by
  let m := timeFreeStieltjes v z
  let w := timeFreeCharacteristic v z
  have hzPos (t : ℝ) : 0 < (z t).im := by rw [hz]; exact hη
  have hK (t : ℝ) (ht : 0 ≤ t) : ‖m t‖ ≤ η⁻¹ := by
    have h := norm_timeFreeStieltjes_le_invHeight v z ht (hzPos t)
    rwa [hz t] at h
  have hIm (t : ℝ) : 0 ≤ (m t).im := timeFreeStieltjes_im_nonneg v z (hzPos t)
  have htAbs : Continuous (fun t : ℝ => |t-s|) := (continuous_id.sub continuous_const).abs
  have htS : Tendsto (fun t : ℝ => |t-s|) (𝓝 s) (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (htAbs.continuousAt (x := s)).tendsto
  have hBound : ∀ᶠ t in 𝓝 s, ‖m t-m s‖ ≤ (‖z t-z s‖+|t-s|/η)/((η/2)*η) := by
    have hδ : ∀ᶠ t in 𝓝 s, |t-s| < η^2/2 :=
      htS.eventually (Iio_mem_nhds (by positivity : 0 < η^2/2))
    filter_upwards [lt_mem_nhds hs,hδ] with t ht htδ
    let z' := z t+((t-s : ℝ) : ℂ)*m t
    have hShift : ‖((t-s : ℝ) : ℂ)*m t‖ ≤ |t-s|/η := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hK t ht.le) (abs_nonneg _)
    have hRatio : |t-s|/η ≤ η/2 := (div_le_iff₀ hη).2
      (htδ.le.trans_eq (by ring))
    have hz' : η/2 ≤ z'.im := by
      have hAbs := (Complex.abs_im_le_norm (((t-s : ℝ) : ℂ)*m t)).trans (hShift.trans hRatio)
      have hLower := (abs_le.mp hAbs).1
      unfold z'
      rw [Complex.add_im,hz t]
      linarith only [hLower]
    have hz'pos := (half_pos hη).trans_le hz'
    have hFixT : stieltjesVector v (z'+(s : ℂ)*m t) = m t := by
      have hEq : z'+(s : ℂ)*m t = w t := by
        rw [show w t = z t+(t : ℂ)*m t from
          timeFreeCharacteristic_eq_z_add_mul v z ht.le (hzPos t).le]
        unfold z'; push_cast; ring
      rw [hEq]
      rfl
    have hFixS : stieltjesVector v (z s+(s : ℂ)*m s) = m s := by
      rw [← timeFreeCharacteristic_eq_z_add_mul v z hs.le (hzPos s).le]
      rfl
    have hComp := norm_scalarGaussian_sub_spectral_le v hs.le hz'pos (hzPos s)
      (hIm t) (hIm s) hFixT hFixS
    rw [hz s] at hComp
    have hTop : ‖z'-z s‖ ≤ ‖z t-z s‖+|t-s|/η := by
      have he : z'-z s = (z t-z s)+((t-s : ℝ) : ℂ)*m t := by unfold z'; ring
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add le_rfl hShift)
    exact hComp.trans ((div_le_div_of_nonneg_right hTop (mul_pos hz'pos hη).le).trans
      (div_le_div_of_nonneg_left ((norm_nonneg _).trans hTop) (mul_pos (half_pos hη) hη)
        (mul_le_mul_of_nonneg_right hz' hη.le)))
  have hZ : Tendsto (fun t => ‖z t-z s‖) (𝓝 s) (𝓝 0) := by
    exact (tendsto_iff_dist_tendsto_zero.mp hzCont).congr' (by
      exact Filter.Eventually.of_forall fun t => dist_eq_norm _ _)
  have hUpper := (hZ.add (htS.div_const η)).div_const ((η/2)*η)
  have hUpper' : Tendsto (fun t => (‖z t-z s‖+|t-s|/η)/((η/2)*η)) (𝓝 s) (𝓝 0) := by
    simpa only [zero_div,zero_add] using hUpper
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hBound hUpper'

/-- The physical characteristic itself is continuous along such a time
path. -/
theorem continuousAt_timeFreeCharacteristic_fixedHeight (v : ι → ℝ) (z : ℝ → ℂ)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (hz : ∀ t, (z t).im = η)
    (hzCont : ContinuousAt z s) :
    ContinuousAt (timeFreeCharacteristic v z) s := by
  have hSt := continuousAt_timeFreeStieltjes_fixedHeight v z hs hη hz hzCont
  have hC : ContinuousAt (fun t : ℝ => z t+(t : ℂ)*timeFreeStieltjes v z t) s :=
    hzCont.add (Complex.continuous_ofReal.continuousAt.mul hSt)
  have hzNonneg (t : ℝ) : 0 ≤ (z t).im := by rw [hz]; exact hη.le
  change Tendsto _ (𝓝 s) (𝓝 _)
  rw [timeFreeCharacteristic_eq_z_add_mul v z hs.le (hzNonneg s)]
  refine hC.tendsto.congr' ?_
  filter_upwards [lt_mem_nhds hs] with t ht
  exact (timeFreeCharacteristic_eq_z_add_mul v z ht.le (hzNonneg t)).symm

end LevyProbe
