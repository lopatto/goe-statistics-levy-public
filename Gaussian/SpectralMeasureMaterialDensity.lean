module

public import Gaussian.SpectralMeasureQuantileTime
public import Gaussian.SpectralMeasureTimeDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Material time derivatives of the density of a general mixed spectral law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- At a fixed full cumulative rank the real part of the Burgers
characteristic velocity cancels, for an arbitrary mixed initial measure. -/
theorem hasDerivWithinAt_spectralMeasure_quantile_density
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {S : Set ℝ} {s lo hi : ℝ} (hs : s ∈ S) (hTimes : ∀ a ∈ S, 0 < a)
    {E : ℝ → ℝ} {m : ℝ → ℝ → ℂ} (hWindow : ∀ a ∈ S, E a ∈ Ioo lo hi)
    (hC : ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) (S ×ˢ Ioo lo hi))
    (hM : ∀ a ∈ S, ∀ e ∈ Ioo lo hi, 0 < (m a e).im ∧
      m a e = spectralMeasureStieltjes μ ((e : ℂ)+(a : ℂ)*m a e))
    (hRank : ∀ a ∈ S, spectralMeasureFreeCDFAt μ a (E a : ℂ) (m a (E a)) =
      spectralMeasureFreeCDFAt μ s (E s : ℂ) (m s (E s))) :
    let w := (E s : ℂ)+(s : ℂ)*m s (E s)
    let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
    HasDerivWithinAt (fun a => (m a (E a)).im/Real.pi)
      (((m s (E s)).im/Real.pi)*(K/(1-(s : ℂ)*K)).re) S s := by
  intro w K
  let d := fun a => m a (E a)
  let z := fun a => (E a : ℂ)
  let R := K/(1-(s : ℂ)*K)
  have hD := hasDerivWithinAt_spectralMeasureFreeCDFAt_quantile_time μ hs hTimes hWindow hC hM hRank
  have hZ : HasDerivWithinAt z (((-(d s).re) : ℝ):ℂ) S s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s hD
  have hPair : Tendsto (fun a : ℝ => (a,E a)) (𝓝[S] s) (𝓝 (s,E s)) :=
    continuousWithinAt_id.prodMk hD.continuousWithinAt
  have hMaps : ∀ᶠ a in 𝓝[S] s, (a,E a) ∈ S ×ˢ Ioo lo hi :=
    Filter.mem_of_superset self_mem_nhdsWithin fun a ha => ⟨ha,hWindow a ha⟩
  have hDcont : ContinuousWithinAt d S s :=
    (hC (s,E s) ⟨hs,hWindow s hs⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hPair,hMaps⟩)
  have hw : 0 < w.im := by
    dsimp only [w]
    rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
    exact mul_pos (hTimes s hs) (hM s hs _ (hWindow s hs)).1
  have hFix (a : ℝ) (ha : a ∈ S) : d a = spectralMeasureStieltjes μ (z a+(a : ℂ)*d a) :=
    (hM a ha _ (hWindow a ha)).2
  have hDer := hasDerivWithinAt_freeSpectralMeasure_time μ hs (hTimes s hs)
    hZ hDcont (by dsimp only [z]; rw [Complex.ofReal_im]) hw hFix
  have hCoeff : (((((-(d s).re) : ℝ):ℂ)+d s)*K)/(1-(s : ℂ)*K) =
      R*(((d s).im : ℂ)*Complex.I) := by
    have he : (((-(d s).re) : ℝ):ℂ)+d s = ((d s).im : ℂ)*Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [he]
    unfold R
    simp only [div_eq_mul_inv]
    ring
  change HasDerivWithinAt d (((((-(d s).re) : ℝ):ℂ)+d s)*K/(1-(s : ℂ)*K)) S s at hDer
  rw [hCoeff] at hDer
  have hReal := (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s hDer).div_const Real.pi
  have hRealCoeff : (R*(((d s).im : ℂ)*Complex.I)).im/Real.pi = ((d s).im/Real.pi)*R.re := by
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_im,Complex.I_re]
    ring
  change HasDerivWithinAt (fun a => (d a).im/Real.pi)
    ((R*(((d s).im : ℂ)*Complex.I)).im/Real.pi) S s at hReal
  rw [hRealCoeff] at hReal
  exact hReal

/-- A squared pole bound and positive real stability give a material
density modulus, including from initial time by continuity.
The initial law may contain atoms outside the bulk. -/
theorem abs_spectralMeasure_quantile_density_sub_initial_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {T lo hi B b D : ℝ}
    (hB : 0 ≤ B) (hb : 0 < b)
    {E ρ : ℝ → ℝ} {m : ℝ → ℝ → ℂ}
    (hWindow : ∀ a ∈ Ioo 0 T, E a ∈ Ioo lo hi)
    (hC : ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) (Ioo 0 T ×ˢ Ioo lo hi))
    (hM : ∀ a ∈ Ioo 0 T, ∀ e ∈ Ioo lo hi, 0 < (m a e).im ∧
      m a e = spectralMeasureStieltjes μ ((e : ℂ)+(a : ℂ)*m a e))
    (hRank : ∀ a ∈ Ioo 0 T, ∀ s ∈ Ioo 0 T,
      spectralMeasureFreeCDFAt μ a (E a : ℂ) (m a (E a)) =
        spectralMeasureFreeCDFAt μ s (E s : ℂ) (m s (E s)))
    (hρ : ContinuousOn ρ (Icc 0 T))
    (hρeq : ∀ a ∈ Ioo 0 T, ρ a = (m a (E a)).im/Real.pi)
    (hρD : ∀ a ∈ Ioo 0 T, ρ a ≤ D)
    (hK : ∀ a ∈ Ioo 0 T,
      let w := (E a : ℂ)+(a : ℂ)*m a (E a)
      let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
      ‖K‖ ≤ B ∧ b ≤ (1-(a : ℂ)*K).re)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |ρ t-ρ 0| ≤ (D*B/b)*t := by
  let K := fun a : ℝ => ∫ x, (spectralCauchyKernel ((E a : ℂ)+(a : ℂ)*m a (E a)) x)^2 ∂μ
  let R := fun a : ℝ => K a/(1-(a : ℂ)*K a)
  have hDer (a : ℝ) (ha : a ∈ Ioo 0 T) : HasDerivAt ρ (ρ a*(R a).re) a := by
    have h := hasDerivWithinAt_spectralMeasure_quantile_density μ ha (fun s hs => hs.1)
      hWindow hC hM (fun s hs => hRank s hs a ha)
    change HasDerivWithinAt (fun s => (m s (E s)).im/Real.pi)
      (((m a (E a)).im/Real.pi)*(R a).re) (Ioo 0 T) a at h
    rw [← hρeq a ha] at h
    exact (h.congr_of_mem hρeq ha).hasDerivAt (isOpen_Ioo.mem_nhds ha)
  have hBound (a : ℝ) (ha : a ∈ Ioo 0 T) : |deriv ρ a| ≤ D*B/b := by
    rw [(hDer a ha).deriv]
    have hp := div_pos (hM a ha _ (hWindow a ha)).1 Real.pi_pos
    rw [← hρeq a ha] at hp
    have hD : 0 ≤ D := hp.le.trans (hρD a ha)
    have hDen : b ≤ ‖1-(a : ℂ)*K a‖ :=
      (hK a ha).2.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hRat : ‖R a‖ ≤ B/b := by
      unfold R
      rw [norm_div]
      exact (div_le_div_of_nonneg_right (hK a ha).1 (hb.trans_le hDen).le).trans
        (div_le_div_of_nonneg_left hB hb hDen)
    rw [abs_mul,abs_of_pos hp,mul_div_assoc]
    exact mul_le_mul (hρD a ha) ((Complex.abs_re_le_norm _).trans hRat) (abs_nonneg _) hD
  have hDiff : DifferentiableOn ℝ ρ (interior (Icc 0 T)) := by
    rw [interior_Icc]
    exact fun a ha => (hDer a ha).differentiableAt.differentiableWithinAt
  have hUp : ρ t-ρ 0 ≤ (D*B/b)*(t-0) :=
    (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hρ hDiff
      (fun a ha => (abs_le.mp (hBound a (by simpa only [interior_Icc] using ha))).2)
      0 (left_mem_Icc.mpr (ht.1.trans ht.2)) t ht ht.1
  have hLo : -(D*B/b)*(t-0) ≤ ρ t-ρ 0 :=
    (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hρ hDiff
      (fun a ha => (abs_le.mp (hBound a (by simpa only [interior_Icc] using ha))).1)
      0 (left_mem_Icc.mpr (ht.1.trans ht.2)) t ht ht.1
  rw [abs_le]
  exact ⟨by simpa only [sub_zero,neg_mul] using hLo,by simpa only [sub_zero] using hUp⟩

end LevyProbe
