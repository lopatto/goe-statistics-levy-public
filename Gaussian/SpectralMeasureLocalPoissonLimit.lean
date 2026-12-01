module

public import Gaussian.PoissonApproxIdentityMovingEnergy
public import Gaussian.SpectralMeasureStieltjes
import Gaussian.SpectralMeasurePoissonMass

/-! The imaginary transform converges to the local bulk density despite exterior atoms. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

private theorem poissonKernel_eq_im_spectralCauchyKernel (w : ℂ) (x : ℝ) :
    poissonKernel w.im (w.re-x) = (spectralCauchyKernel w x).im/Real.pi := by
  have hN : ‖(x : ℂ)-w‖^2 = (w.re-x)^2+w.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [poissonKernel,spectralCauchyKernel_im,hN]
  simp only [div_eq_mul_inv,mul_inv]
  ring

/-- An arbitrary starting measure with a continuous density on a real
neighborhood has the expected imaginary Stieltjes limit from above.
The measure may have singular parts elsewhere. -/
theorem tendsto_im_spectralMeasureStieltjes_div_pi_of_local_density
    {Y : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ] {l : Filter Y}
    [l.IsCountablyGenerated] {E r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    {ρ : ℝ → ℝ} (hρM : Measurable ρ)
    (hρ : ContinuousOn ρ (Icc (E-r) (E+r)))
    (hBound : ∀ x ∈ Icc (E-r) (E+r), ‖ρ x‖ ≤ C)
    (hLocal : ∀ g : ℝ → ℝ, Measurable g →
      (∫ x in Icc (E-r) (E+r), g x ∂μ) = ∫ x in Icc (E-r) (E+r), ρ x*g x)
    {w : Y → ℂ} (hw : Tendsto w l (𝓝 (E : ℂ))) (hY : ∀ᶠ y in l, 0 < (w y).im) :
    Tendsto (fun y => (spectralMeasureStieltjes μ (w y)).im/Real.pi) l (𝓝 (ρ E)) := by
  let J := Icc (E-r) (E+r)
  let f := J.indicator ρ
  let g := fun y x => poissonKernel (w y).im ((w y).re-x)
  let T := fun y => ∫ x in Jᶜ, g y x ∂μ
  have hJE : E ∈ J := ⟨sub_le_self _ hr.le,le_add_of_nonneg_right hr.le⟩
  have hJN : J ∈ 𝓝 E := Icc_mem_nhds (sub_lt_self _ hr) (lt_add_of_pos_right _ hr)
  have hfM : Measurable f := hρM.indicator measurableSet_Icc
  have hfC : ContinuousAt f E := by
    have hEq : ρ =ᶠ[𝓝 E] f := Filter.mem_of_superset hJN fun x hx => (indicator_of_mem hx ρ).symm
    exact ((hρ E hJE).continuousAt hJN).congr hEq
  have hfB (x : ℝ) : ‖f x‖ ≤ C := by
    by_cases hx : x ∈ J
    · rw [show f x = ρ x from indicator_of_mem hx ρ]
      exact hBound x hx
    · rw [show f x = 0 from indicator_of_notMem hx ρ,norm_zero]
      exact hC
  have hRe : Tendsto (fun y => (w y).re) l (𝓝 E) := Complex.continuous_re.continuousAt.tendsto.comp hw
  have hIm : Tendsto (fun y => (w y).im) l (𝓝 0) := Complex.continuous_im.continuousAt.tendsto.comp hw
  have hCoreLim := tendsto_integral_poissonKernel_mul_along hfM hfB hfC hRe hIm hY
  rw [show f E = ρ E from indicator_of_mem hJE ρ] at hCoreLim
  have hClose : ∀ᶠ y in l, |(w y).re-E| < r/2 := by
    have h := hRe.eventually (Metric.ball_mem_nhds E (half_pos hr))
    simpa only [Metric.mem_ball,Real.dist_eq] using h
  have hT : Tendsto T l (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right]
    have hRate : Tendsto (fun y => (w y).im/(Real.pi*(r/2)^2)) l (𝓝 0) := by
      simpa only [zero_div] using hIm.div_const (Real.pi*(r/2)^2)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hRate
    filter_upwards [hClose,hY] with y hy hy₀
    have hTail (x : ℝ) (hx : x ∈ Jᶜ) : r/2 ≤ |(w y).re-x| := by
      have hL : r ≤ |x-E| := by
        by_contra! he
        exact hx ⟨by linarith only [(abs_lt.mp he).1],by linarith only [(abs_lt.mp he).2]⟩
      have hSum := abs_sub_le x (w y).re E
      rw [abs_sub_comm x (w y).re] at hSum
      linarith only [hL,hSum,hy]
    have hPoint (x : ℝ) (hx : x ∈ Jᶜ) : ‖g y x‖ ≤ (w y).im/(Real.pi*(r/2)^2) := by
      rw [Real.norm_of_nonneg (poissonKernel_nonneg hy₀.le _)]
      unfold poissonKernel
      apply div_le_div_of_nonneg_left hy₀.le (by positivity)
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      rw [← sq_abs ((w y).re-x)]
      exact (pow_le_pow_left₀ (half_pos hr).le (hTail x hx) 2).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    have hTbound := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ Jᶜ) hPoint
    have hM : μ.real Jᶜ ≤ 1 := by
      rw [← probReal_univ (μ := μ)]
      exact measureReal_mono (subset_univ _) (measure_ne_top μ _)
    exact hTbound.trans (mul_le_of_le_one_right (by positivity) hM)
  have hSum : Tendsto (fun y => (∫ x, g y x*f x)+T y) l (𝓝 (ρ E)) := by
    simpa only [add_zero] using hCoreLim.add hT
  refine hSum.congr' ?_
  filter_upwards [hY] with y hy
  have hMeas : Measurable (g y) := by
    unfold g poissonKernel
    fun_prop
  have hIC : Integrable (fun x => (spectralCauchyKernel (w y) x).im) μ :=
    Complex.imCLM.integrable_comp (integrable_spectralCauchyKernel μ hy)
  have hG : Integrable (g y) μ := by
    simpa only [g,poissonKernel_eq_im_spectralCauchyKernel,div_eq_mul_inv] using
      hIC.mul_const Real.pi⁻¹
  have hFull : (∫ x, g y x ∂μ) = (spectralMeasureStieltjes μ (w y)).im/Real.pi := by
    simp only [g,poissonKernel_eq_im_spectralCauchyKernel,integral_div,spectralMeasureStieltjes]
    exact congrArg (fun r : ℝ => r/Real.pi) (integral_im (integrable_spectralCauchyKernel μ hy))
  have hCore : (∫ x, g y x*f x) = ∫ x in J, ρ x*g y x := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change g y x*f x = J.indicator (fun x => ρ x*g y x) x
      by_cases hx : x ∈ J <;> simp [f,hx,mul_comm]
  have hLocal' : (∫ x in J, g y x ∂μ) = ∫ x in J, ρ x*g y x := hLocal (g y) hMeas
  change (∫ x, g y x*f x)+(∫ x in Jᶜ, g y x ∂μ) = _
  rw [hCore,← hLocal']
  exact (integral_add_compl (s := J) measurableSet_Icc hG).trans hFull

/-- The physical density has the same initial limit along a moving
positive-time bulk energy. The characteristic displacement vanishes
by the probability-normalized square-root bound. -/
theorem tendsto_freeSpectralMeasure_density_time_zero_of_local_density
    {Y : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ] {l : Filter Y}
    [l.IsCountablyGenerated] {E r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    {ρ : ℝ → ℝ} (hρM : Measurable ρ)
    (hρ : ContinuousOn ρ (Icc (E-r) (E+r)))
    (hBound : ∀ x ∈ Icc (E-r) (E+r), ‖ρ x‖ ≤ C)
    (hLocal : ∀ g : ℝ → ℝ, Measurable g →
      (∫ x in Icc (E-r) (E+r), g x ∂μ) = ∫ x in Icc (E-r) (E+r), ρ x*g x)
    {s e : Y → ℝ} {m : Y → ℂ} (hS : Tendsto s l (𝓝 0)) (hE : Tendsto e l (𝓝 E))
    (hFixed : ∀ᶠ y in l, 0 < s y ∧ 0 < (m y).im ∧
      spectralMeasureStieltjes μ ((e y : ℂ)+(s y : ℂ)*m y) = m y) :
    Tendsto (fun y => (m y).im/Real.pi) l (𝓝 (ρ E)) := by
  let w := fun y => (e y : ℂ)+(s y : ℂ)*m y
  have hSqrt : Tendsto (fun y => Real.sqrt (s y)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hS
  have hB : ∀ᶠ y in l, ‖(s y : ℂ)*m y‖ ≤ Real.sqrt (s y) :=
    hFixed.mono fun y hy => norm_subordination_shift_le_sqrt μ hy.1 (by rw [Complex.ofReal_im])
      hy.2.1 hy.2.2
  have hMove : Tendsto (fun y => (s y : ℂ)*m y) l (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hB hSqrt
  have hEnergy : Tendsto (fun y => (e y : ℂ)) l (𝓝 (E : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hE
  have hW : Tendsto w l (𝓝 (E : ℂ)) := by simpa only [w,add_zero] using hEnergy.add hMove
  have hPos : ∀ᶠ y in l, 0 < (w y).im := hFixed.mono fun y hy => by
    change 0 < ((e y : ℂ)+(s y : ℂ)*m y).im
    rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
    exact mul_pos hy.1 hy.2.1
  exact (tendsto_im_spectralMeasureStieltjes_div_pi_of_local_density μ hr hC hρM hρ hBound
    hLocal hW hPos).congr' (hFixed.mono fun y hy =>
      congrArg (fun z : ℂ => z.im/Real.pi) hy.2.2)

end LevyProbe
