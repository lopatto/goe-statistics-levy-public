module

public import Gaussian.LSYPaddedObservedCenterLocalLaw

/-! The measured padded center in the original physical time and energy. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The continuous observed center evaluated in the physical clock and
converted back to physical energy. -/
def lsyPaddedCenterPhysical (κ T : ℝ) (h : 0 ≤ κ*T)
    (Γ : C(Icc (0:ℝ) (κ*T),ℝ)) (t : ℝ) : ℝ :=
  Γ (projIcc 0 (κ*T) h (κ*t))/κ

theorem continuous_lsyPaddedCenterPhysical (κ T : ℝ) (h : 0 ≤ κ*T)
    (Γ : C(Icc (0:ℝ) (κ*T),ℝ)) : Continuous (lsyPaddedCenterPhysical κ T h Γ) :=
  ((Γ.continuous.comp continuous_projIcc).comp (continuous_const.mul continuous_id)).div_const _

/-- The same measured center keeps its exact native velocity under the
simultaneous rescaling of time and energy. -/
theorem hasDerivAt_lsyPaddedCenterPhysical {μ : Measure ℝ} {n : ℕ} {κ T : ℝ}
    (hκ : 0 < κ) {h : 0 ≤ κ*T} {rank : ℝ} {Γ rate : C(Icc (0:ℝ) (κ*T),ℝ)}
    {Z : DysonWindowPath n (κ*T)} {r energyCap t₀ B Ctrace e : ℝ}
    (hCenter : LSYPaddedObservedCenter μ h rank Γ rate)
    (hLocal : LSYPaddedObservedCenterLocalLaw μ Γ rate Z r energyCap (κ*t₀) B Ctrace e)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) T) :
    let f := lsyPaddedCenterPhysical κ T h Γ
    HasDerivAt f (-(freeSpectralMeasureStieltjes μ (κ*s) ((κ:ℂ)*(f s:ℂ))).re) s := by
  intro f
  have ht : κ*s ∈ Ioo (0:ℝ) (κ*T) := ⟨mul_pos hκ hs.1,mul_lt_mul_of_pos_left hs.2 hκ⟩
  let u : Icc (0:ℝ) (κ*T) := ⟨κ*s,Ioo_subset_Icc_self ht⟩
  have hΓ : HasDerivAt (fun v : ℝ => Γ (projIcc 0 (κ*T) h v)) (-rate u) (κ*s) :=
    (hCenter.derivative u).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hClock : HasDerivAt (fun t : ℝ => κ*t) κ s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul κ
  have hDer : HasDerivAt (fun t : ℝ => Γ (projIcc 0 (κ*T) h (κ*t))) ((-rate u)*κ) s := by
    simpa only [Function.comp_def,smul_eq_mul,mul_comm κ] using hΓ.scomp s hClock
  have hRate := hLocal.rate u ht.1
  have hEval : f s = Γ u/κ := by dsimp only [f,lsyPaddedCenterPhysical]; rw [projIcc_of_mem h u.property]
  have he : (κ:ℂ)*(f s:ℂ) = (Γ u:ℂ) := by
    rw [hEval,← Complex.ofReal_mul]
    congr 1
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ hκ.ne'
  rw [he,← hRate]
  have hScaled := hDer.const_smul κ⁻¹
  have hFn : (κ⁻¹ • (fun t : ℝ => Γ (projIcc 0 (κ*T) h (κ*t)))) = f := by
    funext t
    change κ⁻¹*Γ (projIcc 0 (κ*T) h (κ*t)) = Γ (projIcc 0 (κ*T) h (κ*t))/κ
    rw [div_eq_mul_inv,mul_comm]
  have hCoeff : κ⁻¹ • ((-rate u)*κ) = -rate u := by
    change κ⁻¹*((-rate u)*κ) = -rate u
    rw [mul_comm (-rate u),← mul_assoc,inv_mul_cancel₀ hκ.ne',one_mul]
  rwa [hFn,hCoeff] at hScaled

/-- The reference modulus has the same physical derivative scale after
rescaling both the spectral input and the startup variance. -/
theorem norm_lsyPaddedCenterPhysical_trace_sub_le {μ : Measure ℝ} {n : ℕ} {κ T : ℝ}
    (hκ : 0 < κ) {Γ rate : C(Icc (0:ℝ) (κ*T),ℝ)} {Z : DysonWindowPath n (κ*T)}
    {r energyCap t₀ B Ctrace e : ℝ}
    (hLocal : LSYPaddedObservedCenterLocalLaw μ Γ rate Z r energyCap (κ*t₀) B Ctrace e)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) T) {z₀ z₁ : ℂ}
    (hz₀ : ((κ:ℂ)*z₀).re ∈ Ioo (-(2*r)) (2*r))
    (hz₁ : ((κ:ℂ)*z₁).re ∈ Ioo (-(2*r)) (2*r)) (hη₀ : 0 ≤ z₀.im) (hη₁ : 0 ≤ z₁.im) :
    ‖freeSpectralMeasureStieltjes μ (κ*s) ((κ:ℂ)*z₁)-
      freeSpectralMeasureStieltjes μ (κ*s) ((κ:ℂ)*z₀)‖ ≤ 2*(B/t₀)*‖z₁-z₀‖ := by
  let t : Icc (0:ℝ) (κ*T) := ⟨κ*s,(mul_pos hκ hs.1).le,mul_le_mul_of_nonneg_left hs.2 hκ.le⟩
  have h₀ : 0 ≤ ((κ:ℂ)*z₀).im := by rw [Complex.im_ofReal_mul]; exact mul_nonneg hκ.le hη₀
  have h₁ : 0 ≤ ((κ:ℂ)*z₁).im := by rw [Complex.im_ofReal_mul]; exact mul_nonneg hκ.le hη₁
  have h := hLocal.complex_modulus t (mul_pos hκ hs.1) _ _ hz₀ hz₁ h₀ h₁
  refine h.trans_eq ?_
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hκ]
  field_simp [hκ.ne']

end LevyProbe
