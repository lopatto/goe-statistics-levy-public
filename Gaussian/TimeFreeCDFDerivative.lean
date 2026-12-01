module

public import Gaussian.TimeFreeCharacteristicDerivative
public import Gaussian.FreeSpectralCDF
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The exact transport derivative of the free cumulative distribution. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The free cumulative distribution at positive height, including its
initial Cauchy-smoothed value at time zero. -/
def timeFreeCDF (v : ι → ℝ) (z : ℝ → ℂ) (t : ℝ) : ℝ :=
  1-(freeLogPotentialAtBranch v t (timeFreeCharacteristic v z t)).im/Real.pi

theorem timeFreeCDF_eq_freeBranchCDF (v : ι → ℝ) (z : ℝ → ℂ) {t : ℝ}
    (ht : 0 < t) :
    timeFreeCDF v z t = freeBranchCDF v ht (z t) := by
  simp only [timeFreeCDF,freeBranchCDF,freeLogPotential,timeFreeCharacteristic,dite_eq_left ht]

private theorem hasDerivAt_timeFreeStieltjes_of_characteristic (v : ι → ℝ) (z : ℝ → ℂ)
    {s : ℝ} (hs : 0 < s) (hz : ∀ t, 0 < (z t).im) {z' w' : ℂ}
    (hzD : HasDerivAt z z' s) (hwD : HasDerivAt (timeFreeCharacteristic v z) w' s) :
    HasDerivAt (timeFreeStieltjes v z) ((w'-z'-timeFreeStieltjes v z s)/(s : ℂ)) s := by
  let m := timeFreeStieltjes v z
  let w := timeFreeCharacteristic v z
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hco : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
  have h := (hwD.sub hzD).div hco hsC
  have hh : w s-z s = (s : ℂ)*m s := by
    rw [show w s = z s+(s : ℂ)*m s from
      timeFreeCharacteristic_eq_z_add_mul v z hs.le (hz s).le]
    ring
  have hh' : ((w'-z')*(s : ℂ)-(w s-z s)*1)/(s : ℂ)^2 =
      (w'-z'-m s)/(s : ℂ) := by
    rw [hh]
    field_simp [hsC]
    <;> ring
  change HasDerivAt (fun t => (w t-z t)/(t : ℂ))
    (((w'-z')*(s : ℂ)-(w s-z s)*1)/(s : ℂ)^2) s at h
  rw [hh'] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with t ht
  have he : w t-z t = (t : ℂ)*m t := by
    rw [show w t = z t+(t : ℂ)*m t from
      timeFreeCharacteristic_eq_z_add_mul v z ht.le (hz t).le]
    ring
  change m t = (w t-z t)/(t : ℂ)
  rw [he,mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]

private theorem hasDerivAt_log_timeFreeCharacteristic (v : ι → ℝ) (z : ℝ → ℂ)
    {s : ℝ} (hz : 0 < (z s).im) {w' : ℂ}
    (hwD : HasDerivAt (timeFreeCharacteristic v z) w' s) :
    HasDerivAt (fun t => (Fintype.card ι : ℂ)⁻¹ *
      ∑ i, Complex.log (timeFreeCharacteristic v z t-(v i : ℂ)))
      (-timeFreeStieltjes v z s*w') s := by
  let w := timeFreeCharacteristic v z
  have hw := timeFreeCharacteristic_im_pos v z hz
  have hlog (i : ι) : HasDerivAt (fun t => Complex.log (w t-(v i : ℂ)))
      (-inversePole v (w s) i*w') s := by
    have hslit : w s-(v i : ℂ) ∈ Complex.slitPlane := by
      right
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.ne'
    have h := (Complex.hasDerivAt_log hslit).comp s (hwD.sub_const (v i : ℂ))
    have hflip : w s-(v i : ℂ) = -((v i : ℂ)-w s) := (neg_sub _ _).symm
    simpa only [Function.comp_def,hflip,inv_neg,inversePole] using h
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hlog i).const_mul
    ((Fintype.card ι : ℂ)⁻¹)
  simp only [← Finset.sum_mul,Finset.sum_neg_distrib,neg_mul,mul_neg,← mul_assoc] at hsum
  convert hsum using 1
  unfold timeFreeStieltjes stieltjesVector inversePole w
  ring

/-- Along a positive-height energy path the transport derivative of the
complex primitive separates the energy derivative and the variance flux. -/
theorem hasDerivAt_timeFreeLogPotential (v : ι → ℝ) (z : ℝ → ℂ)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (hz : ∀ t, (z t).im = η)
    {z' : ℂ} (hzD : HasDerivAt z z' s) :
    let m := timeFreeStieltjes v z s
    HasDerivAt (fun t => freeLogPotentialAtBranch v t (timeFreeCharacteristic v z t))
      (-m*z'-m^2/2) s := by
  intro m
  let w := timeFreeCharacteristic v z
  let w' := (z'+m)/(1-(s : ℂ)*inversePoleProductAverage v (w s) (w s))
  have hwD : HasDerivAt w w' s := hasDerivAt_timeFreeCharacteristic_fixedHeight v z hs hη hz hzD
  have hzPos (t : ℝ) : 0 < (z t).im := by rw [hz t]; exact hη
  have hlog := hasDerivAt_log_timeFreeCharacteristic v z (hzPos s) hwD
  have hmD := hasDerivAt_timeFreeStieltjes_of_characteristic v z hs hzPos hzD hwD
  have hco : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
  have hq := (hco.mul (hmD.pow 2)).div_const 2
  have h := hlog.add hq
  convert h using 1
  · rfl
  change -m*z'-m^2/2 = -m*w'+(1*m^2+(s : ℂ)*((2 : ℂ)*m^(2-1)*
    ((w'-z'-m)/(s : ℂ))))/2
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp [hsC]
  <;> ring

/-- At fixed positive height the CDF increases along energies moving
faster than the real part of the inward characteristic speed. -/
theorem hasDerivAt_timeFreeCDF_energyPath (v : ι → ℝ) (E : ℝ → ℝ)
    {s η E' : ℝ} (hs : 0 < s) (hη : 0 < η) (hED : HasDerivAt E E' s) :
    let z := fun t => (E t : ℂ)+(η : ℂ)*Complex.I
    let m := timeFreeStieltjes v z s
    HasDerivAt (timeFreeCDF v z) ((E'+m.re)*m.im/Real.pi) s := by
  intro z m
  have hz (t : ℝ) : (z t).im = η := by simp [z,Complex.mul_im]
  have hzD : HasDerivAt z (E' : ℂ) s :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hED).add_const ((η : ℂ)*Complex.I)
  have hC := hasDerivAt_timeFreeLogPotential v z hs hη hz hzD
  have h := ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hC).div_const Real.pi).const_sub (1 : ℝ)
  convert h using 1
  · rfl
  change (E'+m.re)*m.im/Real.pi = -((-m*(E' : ℂ)-m^2/2).im/Real.pi)
  rw [← neg_div]
  congr 1
  rw [show -m*(E' : ℂ) = (E' : ℂ)*(-m) by ring,
    show m^2/2 = (((1/2 : ℝ) : ℂ))*m^2 by push_cast; ring,
    Complex.sub_im,Complex.im_ofReal_mul,Complex.neg_im,Complex.im_ofReal_mul,pow_two,Complex.mul_im]
  ring

end LevyProbe
