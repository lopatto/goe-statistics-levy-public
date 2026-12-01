module

public import Gaussian.FreeSpectralMeasureCDFAnchor
public import Gaussian.FreeSpectralMeasureCDFRepresentation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The mixed-law trace estimate controls actual spectral counts and rank margins. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- A height interval contributes only a logarithmic loss when the
spectral-transform discrepancy has the inverse-height bound. -/
theorem abs_measureCauchyCDF_pair_sub_le_log
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : ℝ) {a b B : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hTrace : ∀ t ∈ Icc a b, let z := (E : ℂ)+(t : ℂ)*Complex.I
      ‖spectralMeasureStieltjes μ z-spectralMeasureStieltjes ν z‖ ≤ B/t) :
    let F := fun t => measureCauchyCDF μ E t-measureCauchyCDF ν E t
    |F b-F a| ≤ (B/Real.pi)*Real.log (b/a) := by
  intro F
  let G := (fun t => measureCauchyCDF μ E (Real.exp t))-fun t => measureCauchyCDF ν E (Real.exp t)
  let z := fun t : ℝ => (E : ℂ)+(t : ℂ)*Complex.I
  let d := fun t => ((spectralMeasureStieltjes μ (z (Real.exp t))).re-
    (spectralMeasureStieltjes ν (z (Real.exp t))).re)/Real.pi*Real.exp t
  have hb : 0 < b := ha.trans_le hab
  have ho : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  have hExp (t : ℝ) (ht : t ∈ Icc (Real.log a) (Real.log b)) : Real.exp t ∈ Icc a b := by
    rw [← Real.exp_log ha,← Real.exp_log hb]
    exact ⟨Real.exp_le_exp.mpr ht.1,Real.exp_le_exp.mpr ht.2⟩
  have hD (σ : Measure ℝ) [IsProbabilityMeasure σ] (t : ℝ) (ht : 0 < t) :
      HasDerivAt (measureCauchyCDF σ E) ((spectralMeasureStieltjes σ (z t)).re/Real.pi) t := by
    have hZ : 0 < (z t).im := by simpa only [z,Complex.add_im,Complex.ofReal_im,
      Complex.im_ofReal_mul,Complex.I_im,mul_one,zero_add] using ht
    have h := hasDerivAt_verticalFreeSpectralMeasureCDF σ (t := 0) le_rfl E ht
    change HasDerivAt (verticalFreeSpectralMeasureCDF σ 0 E) ((freeSpectralMeasureStieltjes σ 0 (z t)).re/Real.pi) t at h
    rw [freeSpectralMeasureStieltjes_zero σ hZ] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact measureCauchyCDF_eq_verticalFreeSpectralMeasureCDF_zero σ E hu
  have hDer (t : ℝ) : HasDerivAt G (d t) t := by
    have h₁ := (hD μ (Real.exp t) (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)
    have h₂ := (hD ν (Real.exp t) (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)
    simpa only [d,G,F,Function.comp_def,sub_div,sub_mul] using h₁.sub h₂
  have hNorm (t : ℝ) (ht : t ∈ Icc (Real.log a) (Real.log b)) : ‖d t‖ ≤ B/Real.pi := by
    have h := hTrace (Real.exp t) (hExp t ht)
    dsimp only at h
    dsimp only [d]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos t),abs_div,abs_of_pos Real.pi_pos,← Complex.sub_re]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      ((Complex.abs_re_le_norm _).trans h) Real.pi_pos.le) (Real.exp_pos t).le).trans_eq ?_
    field_simp [Real.pi_ne_zero,(Real.exp_pos t).ne']
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hDer t).hasDerivWithinAt) hNorm (convex_Icc (Real.log a) (Real.log b))
    (left_mem_Icc.mpr ho) (right_mem_Icc.mpr ho)
  change ‖F (Real.exp (Real.log b))-F (Real.exp (Real.log a))‖ ≤
    (B/Real.pi)*‖Real.log b-Real.log a‖ at h
  rw [Real.exp_log hb,Real.exp_log ha,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ho),
    ← Real.log_div hb.ne' ha.ne'] at h
  exact h

/-- Two-height smoothing controls the difference of actual closed left masses,
including spectra with deterministic atoms. -/
theorem abs_measureReal_Iic_sub_le_of_spectralTrace
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : ℝ) {η Y B A : ℝ} (hη : 0 < η) (hY : 2*η ≤ Y) (hB : 0 ≤ B)
    (hTrace : ∀ t ∈ Icc η Y, let z := (E : ℂ)+(t : ℂ)*Complex.I
      ‖spectralMeasureStieltjes μ z-spectralMeasureStieltjes ν z‖ ≤ B/t)
    (hAnchor : |measureCauchyCDF μ E Y-measureCauchyCDF ν E Y| ≤ A) :
    let z := (E : ℂ)+(η : ℂ)*Complex.I
    |μ.real (Iic E)-ν.real (Iic E)| ≤
      4*η*((spectralMeasureStieltjes μ z).im+(spectralMeasureStieltjes ν z).im)+
        3*(B/Real.pi)*Real.log (Y/η)+A := by
  intro z
  let f := fun t => measureCauchyCDF μ E t-measureCauchyCDF ν E t
  let B₀ := (B/Real.pi)*Real.log (Y/η)
  have hA (t : ℝ) (ht : t ∈ Icc η Y) : |f t-f Y| ≤ B₀ := by
    have ht' := hη.trans_le ht.1
    have h := abs_measureCauchyCDF_pair_sub_le_log μ ν E ht' ht.2
      (fun u hu => hTrace u ⟨ht.1.trans hu.1,hu.2⟩)
    dsimp only at h
    rw [abs_sub_comm] at h
    have hLog := Real.log_le_log (div_pos (ht'.trans_le ht.2) ht')
      (div_le_div_of_nonneg_left (ht'.trans_le ht.2).le hη ht.1)
    exact h.trans (mul_le_mul_of_nonneg_left hLog (div_nonneg hB Real.pi_pos.le))
  have hη₂ : η ≤ 2*η := by linarith only [hη]
  have h₁ : |f η-f Y| ≤ B₀ := hA η ⟨le_rfl,hη₂.trans hY⟩
  have h₂ : |f (2*η)-f Y| ≤ B₀ := hA (2*η) ⟨hη₂,hY⟩
  have hTwo : |2*f η-f (2*η)-f Y| ≤ 3*B₀ := by
    rw [show 2*f η-f (2*η)-f Y = 2*(f η-f Y)-(f (2*η)-f Y) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    linarith only [h₁,h₂]
  have hMu := abs_twoHeight_measureCauchyCDF_sub_measureReal_Iic_le μ E hη
  have hNu := abs_twoHeight_measureCauchyCDF_sub_measureReal_Iic_le ν E hη
  change |f Y| ≤ A at hAnchor
  let x := 2*measureCauchyCDF μ E η-measureCauchyCDF μ E (2*η)-μ.real (Iic E)
  let y := 2*measureCauchyCDF ν E η-measureCauchyCDF ν E (2*η)-ν.real (Iic E)
  have hEq : μ.real (Iic E)-ν.real (Iic E) = (y-x)+(2*f η-f (2*η)-f Y)+f Y := by
    unfold x y f
    ring
  rw [hEq]
  have h := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hNu hMu)) hTwo)) hAnchor)
  exact h.trans_eq (by unfold B₀ z; ring)

/-- The actual finite-spectrum CDF and the physical free probability CDF
are close on the entire trace corridor. -/
theorem abs_empiricalSpectralCDF_sub_freeSpectralMeasureCDF_le
    {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 ≤ s)
    (hRep : ∀ z : ℂ, 0 < z.im → freeSpectralMeasureStieltjes μ s z = spectralMeasureStieltjes ν z)
    (E : ℝ) {η Y B U C : ℝ} (hη : 0 < η) (hY : 2*η ≤ Y) (hB : 0 ≤ B)
    (hV : ∀ i, |v i-E| ≤ C) (hR : ∀ᵐ x ∂μ, |x-E| ≤ C)
    (hUpper : (freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)).im ≤ U)
    (hTrace : ∀ t ∈ Icc η Y, let z := (E : ℂ)+(t : ℂ)*Complex.I
      ‖stieltjesVector v z-freeSpectralMeasureStieltjes μ s z‖ ≤ B/t) :
    |empiricalSpectralCDF v E-ν.real (Iic E)| ≤
      4*η*(2*U+B/η)+3*(B/Real.pi)*Real.log (Y/η)+
        (2*C+s/Y)/(Real.pi*Y)+s/(2*Real.pi*Y^2) := by
  let σ := finiteVectorSpectralMeasure v
  let _ : IsProbabilityMeasure σ := isProbabilityMeasure_finiteVectorSpectralMeasure hn v
  let z := fun t : ℝ => (E : ℂ)+(t : ℂ)*Complex.I
  have hz (t : ℝ) : (z t).im = t := by simp [z,Complex.mul_im]
  have hY₀ : 0 < Y := (by positivity : 0 < 2*η).trans_le hY
  have hR' : ∀ᵐ x ∂σ, |x-E| ≤ C := by
    have hNorm : Measurable (fun x : ℝ => |x-E|) := (continuous_id.sub continuous_const).abs.measurable
    have hMeas : MeasurableSet {x : ℝ | ¬ |x-E| ≤ C} := (measurableSet_le hNorm measurable_const).compl
    have hZero (i : Fin n) : Measure.dirac (v i) {x | ¬ |x-E| ≤ C} = 0 := by
      rw [Measure.dirac_apply' _ hMeas]
      simp [hV i]
    rw [ae_iff]
    change finiteVectorSpectralMeasure v {x | ¬ |x-E| ≤ C} = 0
    rw [finiteVectorSpectralMeasure,Measure.smul_apply,smul_eq_mul,
      ← Measure.sum_fintype,Measure.sum_apply _ hMeas]
    simp only [hZero,tsum_zero,mul_zero]
  have hA := abs_verticalFreeSpectralMeasureCDF_sub_half_le μ hs E hY₀ hR
  have hS := abs_verticalFreeSpectralMeasureCDF_sub_half_le σ (t := 0) le_rfl E hY₀ hR'
  have hEq := verticalFreeSpectralMeasureCDF_eq_of_freeSpectralMeasureStieltjes_eq μ ν hs hRep E hY₀
  rw [← measureCauchyCDF_eq_verticalFreeSpectralMeasureCDF_zero ν E hY₀] at hEq
  rw [← measureCauchyCDF_eq_verticalFreeSpectralMeasureCDF_zero σ E hY₀,zero_div,add_zero,zero_div,add_zero] at hS
  have hY' : |measureCauchyCDF σ E Y-measureCauchyCDF ν E Y| ≤
      (2*C+s/Y)/(Real.pi*Y)+s/(2*Real.pi*Y^2) := by
    rw [← hEq]
    have hA' : |1/2-verticalFreeSpectralMeasureCDF μ s E Y| ≤
        (C+s/Y)/(Real.pi*Y)+s/(2*Real.pi*Y^2) := by
      rw [abs_sub_comm]
      exact hA
    exact ((abs_sub_le _ (1/2) _).trans (add_le_add hS hA')).trans_eq (by ring)
  have ht (t : ℝ) (ht : η ≤ t) : 0 < (z t).im := (hz t).symm ▸ hη.trans_le ht
  have hN (t : ℝ) (h : t ∈ Icc η Y) : ‖spectralMeasureStieltjes σ (z t)-spectralMeasureStieltjes ν (z t)‖ ≤ B/t := by
    rw [← hRep _ (ht t h.1)]
    simpa only [σ,spectralMeasureStieltjes_finiteVector_eq_stieltjesVector,z] using hTrace t h
  have hIm : (spectralMeasureStieltjes σ (z η)).im+(spectralMeasureStieltjes ν (z η)).im ≤ 2*U+B/η := by
    rw [← hRep _ (ht η le_rfl)]
    have h := hN η ⟨le_rfl,(by linarith only [hη,hY] : η ≤ Y)⟩
    rw [← hRep _ (ht η le_rfl)] at h
    have h' := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans h)
    rw [Complex.sub_im] at h'
    linarith only [h',hUpper]
  have h := abs_measureReal_Iic_sub_le_of_spectralTrace σ ν E hη hY hB hN hY'
  rw [finiteVectorSpectralMeasure_real_Iic_eq_empiricalSpectralCDF] at h
  have hSmall := mul_le_mul_of_nonneg_left hIm (show 0 ≤ 4*η by positivity)
  change |empiricalSpectralCDF v E-ν.real (Iic E)| ≤ _ at h ⊢
  linarith only [h,hSmall]

end LevyProbe
