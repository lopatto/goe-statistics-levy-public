module

public import Gaussian.TimeFreeCDFDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Displacement barriers for the time-dependent free cumulative distribution. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem norm_timeFreeStieltjes_le_inv_sqrt (v : ι → ℝ) (z : ℝ → ℂ)
    {t : ℝ} (ht : 0 < t) (hz : 0 ≤ (z t).im) :
    ‖timeFreeStieltjes v z t‖ ≤ (Real.sqrt t)⁻¹ := by
  have h := norm_freeBranchPoint_sub_le_sqrt v ht hz
  have hW : timeFreeCharacteristic v z t = freeBranchPoint v ht (z t) := by
    simp only [timeFreeCharacteristic,dite_eq_left ht]
  rw [← hW,timeFreeCharacteristic_eq_z_add_mul v z ht.le hz,add_sub_cancel_left,
    norm_mul,Complex.norm_of_nonneg ht.le] at h
  have hS := Real.sqrt_pos.2 ht
  rw [← div_one (‖timeFreeStieltjes v z t‖), ← one_div]
  rw [div_le_div_iff₀ zero_lt_one hS,one_mul,mul_comm]
  have hEq : Real.sqrt t*(Real.sqrt t*‖timeFreeStieltjes v z t‖) =
      t*‖timeFreeStieltjes v z t‖ := by
    rw [← mul_assoc, Real.mul_self_sqrt ht.le]
  apply (mul_le_mul_iff_right₀ hS).1
  rw [hEq,mul_one]
  exact h

private theorem continuousAt_timeFreeCharacteristic_zero (v : ι → ℝ) (z : ℝ → ℂ)
    (hz : ∀ t, 0 ≤ (z t).im) (hzCont : ContinuousAt z 0) :
    ContinuousAt (timeFreeCharacteristic v z) 0 := by
  let w := timeFreeCharacteristic v z
  have hW : w 0 = z 0 := by simp [w,timeFreeCharacteristic]
  have hNorm (t : ℝ) : ‖w t-z t‖ ≤ Real.sqrt t := by
    by_cases ht : 0 < t
    · simpa only [w,timeFreeCharacteristic,dite_eq_left ht] using
        norm_freeBranchPoint_sub_le_sqrt v ht (hz t)
    · simp only [w,timeFreeCharacteristic,dite_eq_right ht,sub_self,norm_zero, Real.sqrt_nonneg]
  have hL : Tendsto (fun t => Real.sqrt t) (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
  have hDiff : Tendsto (fun t => w t-z t) (𝓝 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall hNorm) hL)
  change Tendsto w (𝓝 0) (𝓝 (w 0))
  rw [hW]
  simpa only [sub_add_cancel,zero_add] using hDiff.add hzCont.tendsto

/-- Positive-height free cumulative distributions are continuous along
continuous energy paths, including at their Cauchy-smoothed initial value. -/
theorem continuousAt_timeFreeCDF_fixedHeight (v : ι → ℝ) (z : ℝ → ℂ)
    {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hz : ∀ t, (z t).im = η)
    (hzCont : ContinuousAt z s) :
    ContinuousAt (timeFreeCDF v z) s := by
  let w := timeFreeCharacteristic v z
  have hzPos (t : ℝ) : 0 < (z t).im := by rw [hz]; exact hη
  have hwPos := timeFreeCharacteristic_im_pos v z (hzPos s)
  have hw : ContinuousAt w s := by
    rcases hs.eq_or_lt with he | hp
    · subst s
      exact continuousAt_timeFreeCharacteristic_zero v z (fun _ => (hzPos _).le) hzCont
    · exact continuousAt_timeFreeCharacteristic_fixedHeight v z hp hη hz hzCont
  have hlog (i : ι) : ContinuousAt (fun t => Complex.log (w t-(v i : ℂ))) s := by
    have hslit : w s-(v i : ℂ) ∈ Complex.slitPlane := by
      right
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hwPos.ne'
    exact (hw.sub continuousAt_const).clog hslit
  have hpole (i : ι) : ContinuousAt (fun t => inversePole v (w t) i) s := by
    unfold inversePole
    apply (continuousAt_const.sub hw).inv₀
    intro he
    change ((v i : ℂ)-w s) = 0 at he
    exact hwPos.ne' (by simpa only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,
      zero_sub,neg_eq_zero] using congrArg Complex.im he)
  have hM : ContinuousAt (timeFreeStieltjes v z) s := by
    unfold timeFreeStieltjes stieltjesVector
    exact continuousAt_const.mul (tendsto_finsetSum _ fun i _ => (hpole i).tendsto)
  have hLog : ContinuousAt (fun t => (Fintype.card ι : ℂ)⁻¹ *
      ∑ i, Complex.log (w t-(v i : ℂ))) s :=
    continuousAt_const.mul (tendsto_finsetSum _ fun i _ => (hlog i).tendsto)
  have hTime : ContinuousAt (fun t : ℝ => (t : ℂ)) s := Complex.continuous_ofReal.continuousAt
  exact continuousAt_const.sub
    (((Complex.continuous_im.continuousAt).comp
      (hLog.add ((hTime.mul (hM.pow 2)).div_const 2))).div_const Real.pi)

private theorem hasDerivAt_energy_add_two_sqrt (E : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => E+2*Real.sqrt u) (Real.sqrt t)⁻¹ t := by
  have h := ((Real.hasDerivAt_sqrt ht.ne').const_mul 2).const_add E
  convert h using 1
  have hS := (Real.sqrt_pos.2 ht).ne'
  field_simp [hS]

private theorem hasDerivAt_energy_sub_two_sqrt (E : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => E-2*Real.sqrt u) (-(Real.sqrt t)⁻¹) t := by
  convert (hasDerivAt_energy_add_two_sqrt (-E) ht).neg using 1
  ext u
  simp only [Pi.neg_apply]
  ring

/-- The CDF at fixed height lies between cumulative functions propagated
by the left and right displacement barriers. -/
theorem timeFreeCDF_displacement_barriers (v : ι → ℝ) (E : ℝ)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    let z := fun _ : ℝ => (E : ℂ)+(η : ℂ)*Complex.I
    freeBranchCDF v hs (((E-2*Real.sqrt s : ℝ) : ℂ)+(η : ℂ)*Complex.I) ≤
        timeFreeCDF v z 0 ∧
    timeFreeCDF v z 0 ≤
        freeBranchCDF v hs (((E+2*Real.sqrt s : ℝ) : ℂ)+(η : ℂ)*Complex.I) := by
  intro z
  let Eplus := fun t : ℝ => E+2*Real.sqrt t
  let Eminus := fun t : ℝ => E-2*Real.sqrt t
  let zp := fun t => (Eplus t : ℂ)+(η : ℂ)*Complex.I
  let zm := fun t => (Eminus t : ℂ)+(η : ℂ)*Complex.I
  have hC (f : ℝ → ℝ) (hf : Continuous f) :
      ContinuousOn (timeFreeCDF v (fun t => (f t : ℂ)+(η : ℂ)*Complex.I)) (Icc 0 s) := by
    intro t ht
    exact (continuousAt_timeFreeCDF_fixedHeight v _ ht.1 hη
      (by simp [Complex.mul_im]) ((Complex.continuous_ofReal.comp hf).add
        continuous_const).continuousAt).continuousWithinAt
  have hpC : ContinuousOn (timeFreeCDF v zp) (Icc 0 s) :=
    hC Eplus (continuous_const.add (Real.continuous_sqrt.const_mul 2))
  have hmC : ContinuousOn (timeFreeCDF v zm) (Icc 0 s) :=
    hC Eminus (continuous_const.sub (Real.continuous_sqrt.const_mul 2))
  have hpD (t : ℝ) (ht : 0 < t) :
      HasDerivAt (timeFreeCDF v zp)
        (((Real.sqrt t)⁻¹+(timeFreeStieltjes v zp t).re)*
          (timeFreeStieltjes v zp t).im/Real.pi) t :=
    hasDerivAt_timeFreeCDF_energyPath v Eplus ht hη (hasDerivAt_energy_add_two_sqrt E ht)
  have hmD (t : ℝ) (ht : 0 < t) :
      HasDerivAt (timeFreeCDF v zm)
        ((-(Real.sqrt t)⁻¹+(timeFreeStieltjes v zm t).re)*
          (timeFreeStieltjes v zm t).im/Real.pi) t :=
    hasDerivAt_timeFreeCDF_energyPath v Eminus ht hη (hasDerivAt_energy_sub_two_sqrt E ht)
  have hp : MonotoneOn (timeFreeCDF v zp) (Icc 0 s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hpC
    · intro t ht
      rw [interior_Icc] at ht
      exact (hpD t ht.1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hpD t ht.1).deriv]
      have hzPos : 0 < (zp t).im := by simpa [zp,Complex.mul_im] using hη
      have hr := (Complex.abs_re_le_norm (timeFreeStieltjes v zp t)).trans
        (norm_timeFreeStieltjes_le_inv_sqrt v zp ht.1 hzPos.le)
      exact div_nonneg (mul_nonneg (by linarith only [(abs_le.mp hr).1])
        (timeFreeStieltjes_im_nonneg v zp hzPos)) Real.pi_pos.le
  have hm : AntitoneOn (timeFreeCDF v zm) (Icc 0 s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hmC
    · intro t ht
      rw [interior_Icc] at ht
      exact (hmD t ht.1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hmD t ht.1).deriv]
      have hzPos : 0 < (zm t).im := by simpa [zm,Complex.mul_im] using hη
      have hr := (Complex.abs_re_le_norm (timeFreeStieltjes v zm t)).trans
        (norm_timeFreeStieltjes_le_inv_sqrt v zm ht.1 hzPos.le)
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [(abs_le.mp hr).2])
          (timeFreeStieltjes_im_nonneg v zm hzPos)) Real.pi_pos.le
  have heq (w : ℝ → ℂ) (hw : w 0 = z 0) : timeFreeCDF v w 0 = timeFreeCDF v z 0 := by
    simp [timeFreeCDF,timeFreeCharacteristic,hw]
  have hp0 := heq zp (by simp [zp,Eplus,z])
  have hm0 := heq zm (by simp [zm,Eminus,z])
  have hzero : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl,hs.le⟩
  have hsI : s ∈ Icc 0 s := ⟨hs.le,le_rfl⟩
  exact ⟨by simpa only [hm0,timeFreeCDF_eq_freeBranchCDF v zm hs] using hm hzero hsI hs.le,
    by simpa only [hp0,timeFreeCDF_eq_freeBranchCDF v zp hs] using hp hzero hsI hs.le⟩

end LevyProbe
