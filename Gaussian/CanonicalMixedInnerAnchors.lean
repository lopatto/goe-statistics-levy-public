module

public import Gaussian.CanonicalMixedBulkWindow

/-! Physical velocities and two-sided classical spacing on one common mixed bulk band. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The exact mixed classical position for an inner anchor stays in the
common spectral window and has its continuous physical velocity through
variance time zero. -/
theorem canonicalMixedBulkWindow_inner_anchor
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {E R T t₀ c D b V P ρ₀ e : ℝ}
    (hT : 0 ≤ T) (hR : 0 < R) (ht₀ : 0 < t₀) (hc : 0 < c) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hData : CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀)
    (he : |e-E| ≤ R/4) (hSmall : 2*D*Real.sqrt T < c*(R/2)) (hAtom : μ {e} = 0) :
    let S := Ioc (0 : ℝ) T
    let F := fun t x => (freeSpectralMeasureLaw μ t).real (Iic x)
    let γ := fun t => classicalSpectralLocation (F t) (μ.real (Iic e))
    let m := fun t x => freeSpectralMeasureStieltjes μ t (x:ℂ)
    γ 0 = e ∧
    (∀ t ∈ Icc 0 T, γ t ∈ Icc (E-R) (E+R) ∧ F t (γ t) = μ.real (Iic e) ∧
      |γ t-e| ≤ 2*D*Real.sqrt t/c) ∧
    ∃ rate : ℝ → ℝ, ContinuousOn rate (Icc 0 T) ∧
      (∀ t ∈ S, rate t = (m t (γ t)).re) ∧
      Tendsto (fun t => (m t (γ t)).re) (𝓝[S] 0) (𝓝 (rate 0)) ∧
      ContinuousOn γ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (-(rate t)) (Icc 0 T) t := by
  intro S F γ m
  have heL := (abs_le.mp he).1
  have heR := (abs_le.mp he).2
  have hInitial : Icc (e-R/2) (e+R/2) ⊆ Icc (E-R) (E+R) := by
    intro x hx
    exact ⟨by linarith only [heL,hx.1,hR],by linarith only [heR,hx.2,hR]⟩
  have hBranch : Ioo (e-2*(R/2)) (e+2*(R/2)) ⊆ Ioo (E-2*R) (E+2*R) := by
    intro x hx
    exact ⟨by linarith only [heL,hx.1,hR],by linarith only [heR,hx.2,hR]⟩
  have hPole (z : ℂ) (hz : z ∈ Metric.ball (e:ℂ) (R/2) ∩ {w : ℂ | 0 < w.im}) :
      ‖∫ x, (spectralCauchyKernel z x)^2 ∂μ‖ ≤ P/t₀ := by
    have hz' : ‖z-(e:ℂ)‖ < R/2 := by simpa only [Metric.mem_ball,dist_eq_norm] using hz.1
    have hRe := Complex.abs_re_le_norm (z-(e:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at hRe
    have hb := (abs_sub_le z.re e E).trans (add_le_add (hRe.trans hz'.le) he)
    exact (hData.initialPole z hz.2 (hb.trans (by linarith only [hR,Real.sqrt_nonneg T]))).2
  obtain ⟨hZero,hRank,hVelocity⟩ := exists_freeSpectralMeasureLaw_classical_center_rate μ hT (half_pos hR)
    hc hD (div_nonneg hP ht₀.le) hSmall hAtom (hData.initialContinuous.mono hInitial)
    (fun x hx y hy hxy => (hData.initialCumulativeBounds x (hInitial hx) y (hInitial hy) hxy).1)
    (hData.continuousBranch.mono (fun _ h => ⟨h.1,hBranch h.2⟩))
    (fun t ht z hz => ⟨(hData.physical t ht z (hBranch hz)).1,(hData.physical t ht z (hBranch hz)).2.1,
      (hData.physical t ht z (hBranch hz)).2.2.1,hData.boundary t ht z (hBranch hz)⟩) hPole
  exact ⟨hZero,fun t ht => ⟨hInitial (Ioo_subset_Icc_self (hRank t ht).1),(hRank t ht).2⟩,hVelocity⟩

/-- The true cumulative has the same lower and upper linear growth on the
common inner interval, including the initial continuous-plus-atomic law. -/
theorem canonicalMixedBulkWindow_cumulative_bounds
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {E R T t₀ c D b V P ρ₀ : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hData : CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let F := fun e => (freeSpectralMeasureLaw μ t).real (Iic e)
    ∀ x ∈ Icc (E-R) (E+R), ∀ y ∈ Icc (E-R) (E+R), x ≤ y →
      c*(y-x) ≤ F y-F x ∧ F y-F x ≤ D*(y-x) := by
  intro F x hx y hy hxy
  rcases lt_or_eq_of_le ht.1 with hPos|hZero
  · let I := Icc (E-R) (E+R)
    let J := Ioo (E-2*R) (E+2*R)
    let m := fun e : ℝ => freeSpectralMeasureStieltjes μ t (e:ℂ)
    have ht' : t ∈ Ioc 0 T := ⟨hPos,ht.2⟩
    have hI : I ⊆ J := by
      intro z hz
      exact ⟨by linarith only [hz.1,hR],by linarith only [hz.2,hR]⟩
    have hM : ContinuousOn m J := hData.continuousBranch.comp'
      (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨ht',hz⟩)
    have hDer (z : ℝ) (hz : z ∈ J) : HasDerivAt F ((m z).im/Real.pi) z := by
      have hPosM (e : ℝ) (he : e ∈ J) : 0 < (m e).im :=
        (div_pos_iff_of_pos_right Real.pi_pos).mp (hc.trans_le (hData.physical t ht' e he).1)
      apply hasDerivAt_freeSpectralMeasureCDF_measureReal_Iic μ (freeSpectralMeasureLaw μ t) hPos
        (fun _ hw => (freeSpectralMeasureLaw_stieltjes μ hPos.le hw).symm) isOpen_Ioo hz hM
      · intro e he
        rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
        exact mul_pos hPos (hPosM e he)
      · exact fun e he => (hData.physical t ht' e he).2.2.1.symm
      · exact hData.boundary t ht'
    have hFC : ContinuousOn F I := fun z hz =>
      (hDer z (hI hz)).continuousAt.continuousWithinAt
    have hFD : DifferentiableOn ℝ F (interior I) := fun z hz =>
      (hDer z (hI (interior_subset hz))).differentiableAt.differentiableWithinAt
    refine ⟨(convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hFC hFD ?_ x hx y hy hxy,
      (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hFC hFD ?_ x hx y hy hxy⟩
    · intro z hz
      have hz' := hI (interior_subset hz)
      rw [(hDer z hz').deriv]
      exact (hData.physical t ht' z hz').1
    · intro z hz
      have hz' := hI (interior_subset hz)
      rw [(hDer z hz').deriv]
      exact (hData.physical t ht' z hz').2.1
  · subst t
    simpa only [F,freeSpectralMeasureLaw_zero] using hData.initialCumulativeBounds x hx y hy hxy

/-- Two true inner ranks inherit signed spacing with both normalization
constants directly from the mixed bulk density corridor. -/
theorem canonicalMixedBulkWindow_signed_classical_spacing
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {E R T t₀ c D b V P ρ₀ : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hD : 0 < D) (hData : CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀)
    {t x y p q : ℝ} (ht : t ∈ Icc 0 T)
    (hx : x ∈ Icc (E-R) (E+R)) (hy : y ∈ Icc (E-R) (E+R))
    (hp : (freeSpectralMeasureLaw μ t).real (Iic x) = p)
    (hq : (freeSpectralMeasureLaw μ t).real (Iic y) = q) (hpq : p ≤ q) :
    (q-p)/D ≤ y-x ∧ y-x ≤ (q-p)/c := by
  have hg := canonicalMixedBulkWindow_cumulative_bounds μ hR hc hData ht
  have hxy : x ≤ y := by
    by_contra! h
    have hl := (hg y hy x hx h.le).1
    simp only [hp,hq] at hl
    nlinarith only [hl,hpq,mul_pos hc (sub_pos.mpr h)]
  obtain ⟨hLower,hUpper⟩ := hg x hx y hy hxy
  simp only [hp,hq] at hLower hUpper
  exact ⟨(div_le_iff₀ hD).mpr (hUpper.trans_eq (mul_comm _ _)),
    (le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le hLower)⟩

end LevyProbe
