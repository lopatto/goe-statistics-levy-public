module

public import Gaussian.TimeFreeStieltjes
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Differentiation of the time-dependent scalar characteristic at positive height. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Pairing the inverse poles at two points gives the exact divided
difference of the finite Stieltjes transform. -/
def inversePoleProductAverage (v : ι → ℝ) (w w' : ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹*∑ i, inversePole v w i*inversePole v w' i

omit [Nonempty ι] in
theorem stieltjesVector_sub_eq_mul_inversePoleProductAverage (v : ι → ℝ)
    {w w' : ℂ} (hw : 0 < w.im) (hw' : 0 < w'.im) :
    stieltjesVector v w-stieltjesVector v w' = (w-w')*inversePoleProductAverage v w w' := by
  have hne (a : ℝ) (q : ℂ) (hq : 0 < q.im) : (a : ℂ)-q ≠ 0 := by
    intro h
    exact hq.ne' (by simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,Complex.zero_im,
      neg_eq_zero] using congrArg Complex.im h)
  unfold stieltjesVector inversePoleProductAverage
  rw [← mul_sub,← Finset.sum_sub_distrib]
  conv_rhs => rw [mul_left_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold inversePole
  field_simp [hne (v i) w hw,hne (v i) w' hw']
  <;> ring

omit [Nonempty ι] in
theorem continuousAt_inversePoleProductAverage_left (v : ι → ℝ)
    {w : ℂ} (hw : 0 < w.im) (w' : ℂ) :
    ContinuousAt (fun q => inversePoleProductAverage v q w') w := by
  have h (i : ι) : ContinuousAt (fun q => inversePole v q i*inversePole v w' i) w := by
    have hp : ((v i : ℂ)-w) ≠ 0 := by
      intro he
      exact hw.ne' (by simpa using congrArg Complex.im he)
    unfold inversePole
    exact ((continuousAt_const.sub continuousAt_id).inv₀ hp).mul continuousAt_const
  have hSum : ContinuousAt (fun q => ∑ i, inversePole v q i*inversePole v w' i) w :=
    tendsto_finsetSum Finset.univ (fun i _ => (h i).tendsto)
  unfold inversePoleProductAverage
  exact continuousAt_const.mul hSum

omit [Nonempty ι] in
theorem norm_inversePoleProductAverage_self_le_im_ratio (v : ι → ℝ)
    {w : ℂ} (hw : 0 < w.im) :
    ‖inversePoleProductAverage v w w‖ ≤ (stieltjesVector v w).im/w.im := by
  have hEq : (stieltjesVector v w).im/w.im =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖inversePole v w i‖^2 := by
    rw [stieltjesVector_im]
    have hi (i : ι) : w.im/Complex.normSq ((v i : ℂ)-w) =
        w.im*‖inversePole v w i‖^2 := by
      rw [Complex.sq_norm,inversePole,map_inv₀,div_eq_mul_inv]
    simp_rw [hi,← Finset.mul_sum]
    field_simp [hw.ne']
  unfold inversePoleProductAverage
  rw [norm_mul,norm_inv,Complex.norm_natCast,hEq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul, pow_two]

/-- The derivative along a real time path is obtained by dividing
the spectral derivative plus the transform by the stable characteristic slope. -/
theorem hasDerivAt_timeFreeCharacteristic_fixedHeight (v : ι → ℝ) (z : ℝ → ℂ)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (hz : ∀ t, (z t).im = η)
    {z' : ℂ} (hzDeriv : HasDerivAt z z' s) :
    let w := timeFreeCharacteristic v z
    let m := timeFreeStieltjes v z
    let K := inversePoleProductAverage v (w s) (w s)
    HasDerivAt w ((z'+m s)/(1-(s : ℂ)*K)) s := by
  intro w m K
  let k := fun t => inversePoleProductAverage v (w t) (w s)
  let d := fun t => (1 : ℂ)-(s : ℂ)*k t
  have hzPos (t : ℝ) : 0 < (z t).im := by rw [hz]; exact hη
  have hW (t : ℝ) : 0 < (w t).im := timeFreeCharacteristic_im_pos v z (hzPos t)
  have hmeq (t : ℝ) (ht : 0 ≤ t) : w t = z t+(t : ℂ)*m t :=
    timeFreeCharacteristic_eq_z_add_mul v z ht (hzPos t).le
  have hDen : d s ≠ 0 := by
    have h := norm_inversePoleProductAverage_self_le_im_ratio v (hW s)
    have hRatio : s*((m s).im/(w s).im) < 1 := by
      rw [← mul_div_assoc, div_lt_one (hW s)]
      have hw := congrArg Complex.im (hmeq s hs.le)
      rw [Complex.add_im,Complex.im_ofReal_mul,hz s] at hw
      linarith only [hη,hw]
    have hNorm : ‖(s : ℂ)*k s‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg hs.le]
      exact (mul_le_mul_of_nonneg_left h hs.le).trans_lt hRatio
    unfold d
    intro he
    rw [sub_eq_zero,eq_comm] at he
    rw [he,norm_one] at hNorm
    exact (lt_irrefl _ hNorm)
  have hM : ContinuousAt m s :=
    continuousAt_timeFreeStieltjes_fixedHeight v z hs hη hz hzDeriv.continuousAt
  have hw : ContinuousAt w s :=
    continuousAt_timeFreeCharacteristic_fixedHeight v z hs hη hz hzDeriv.continuousAt
  have hk : ContinuousAt k s := (continuousAt_inversePoleProductAverage_left v (hW s) (w s)).comp hw
  have hd : ContinuousAt d s := continuousAt_const.sub (continuousAt_const.mul hk)
  have hmLimit : Tendsto m (𝓝[≠] s) (𝓝 (m s)) := hM.mono_left nhdsWithin_le_nhds
  have hdLimit : Tendsto d (𝓝[≠] s) (𝓝 (d s)) := hd.mono_left nhdsWithin_le_nhds
  have hSlope : Tendsto (fun t => (slope z s t+m t)/(d t)) (𝓝[≠] s) (𝓝 ((z'+m s)/(d s))) :=
    (hzDeriv.tendsto_slope.add hmLimit).div hdLimit hDen
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply hSlope.congr'
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hs),
    self_mem_nhdsWithin (s := ({s} : Set ℝ)ᶜ) (a := s),
    (hd.eventually_ne hDen).filter_mono nhdsWithin_le_nhds] with t ht hts hdt
  have hts' : t ≠ s := hts
  have htc : ((t-s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hts')
  have hSt : m t - m s = (w t-w s)*k t :=
    stieltjesVector_sub_eq_mul_inversePoleProductAverage v (hW t) (hW s)
  have hEq : (w t-w s)*d t = (z t-z s)+((t-s : ℝ) : ℂ)*m t := by
    have he : w t-w s = (z t-z s)+((t-s : ℝ) : ℂ)*m t+(s : ℂ)*(m t-m s) := by
      rw [hmeq t ht.le, hmeq s hs.le]
      push_cast
      ring
    rw [hSt] at he
    unfold d
    linear_combination he
  symm
  apply (eq_div_iff hdt).mpr
  simp only [slope_def_module,RCLike.real_smul_eq_coe_mul,RCLike.ofReal_inv]
  rw [mul_assoc,hEq,mul_add]
  congr 1
  change (((t-s : ℝ) : ℂ)⁻¹) * (((t-s : ℝ) : ℂ)*m t) = m t
  rw [← mul_assoc,inv_mul_cancel₀ htc,one_mul]

end LevyProbe
