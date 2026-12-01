module

public import Gaussian.FreeSpectralMeasureDistribution
public import Gaussian.MixedClassicalCenterBracket
public import Gaussian.MixedCenterVelocityClosedTime

/-! Exact full cumulative center and closed-time drift of the mixed probability law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The canonical mixed classical center stays in the physical window and
has the closed-time velocity of its actual real Stieltjes transform.
The initial chart supplies its left rank, and the all-height pole bound
gives the exact rate at time zero. -/
theorem exists_freeSpectralMeasureLaw_classical_center_rate
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {T E R c D B : ℝ}
    (hT : 0 ≤ T) (hR : 0 < R) (hc : 0 < c) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hScale : 2*D*Real.sqrt T < c*R) (hAtom : μ {E} = 0)
    (hDensityC : ContinuousOn (fun x : ℝ => μ.real (Iic x)) (Icc (E-R) (E+R)))
    (hDensityGrow : ∀ x ∈ Icc (E-R) (E+R), ∀ y ∈ Icc (E-R) (E+R), x ≤ y →
      c*(y-x) ≤ μ.real (Iic y)-μ.real (Iic x)) :
    let S := Ioc (0 : ℝ) T
    let J := Ioo (E-2*R) (E+2*R)
    let m := fun t x => freeSpectralMeasureStieltjes μ t (x : ℂ)
    let F := fun t x => (freeSpectralMeasureLaw μ t).real (Iic x)
    let γ := fun t => classicalSpectralLocation (F t) (μ.real (Iic E))
    ContinuousOn (fun p : ℝ×ℝ => m p.1 p.2) (S ×ˢ J) →
    (∀ t ∈ S, ∀ x ∈ J,
      c ≤ (m t x).im/Real.pi ∧ (m t x).im/Real.pi ≤ D ∧
      spectralMeasureStieltjes μ ((x : ℂ)+(t : ℂ)*m t x) = m t x ∧
      Tendsto (fun η : ℝ => freeSpectralMeasureStieltjes μ t ((x : ℂ)+(η : ℂ)*Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (m t x))) →
    (∀ w ∈ Metric.ball (E:ℂ) R ∩ {z : ℂ | 0 < z.im}, ‖∫ x, (spectralCauchyKernel w x)^2 ∂μ‖ ≤ B) →
    γ 0 = E ∧
    (∀ t ∈ Icc 0 T, γ t ∈ Ioo (E-R) (E+R) ∧ F t (γ t) = μ.real (Iic E) ∧
      |γ t-E| ≤ 2*D*Real.sqrt t/c) ∧
    ∃ rate : ℝ → ℝ, ContinuousOn rate (Icc 0 T) ∧
      (∀ t ∈ S, rate t = (m t (γ t)).re) ∧
      Tendsto (fun t => (m t (γ t)).re) (𝓝[S] 0) (𝓝 (rate 0)) ∧
      ContinuousOn γ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (-(rate t)) (Icc 0 T) t := by
  intro S J m F γ hC hPhys hPole
  let I := Icc (E-R) (E+R)
  have hE : E ∈ I := ⟨sub_le_self _ hR.le,le_add_of_nonneg_right hR.le⟩
  have hI : I ⊆ J := fun x hx =>
    ⟨by linarith only [hx.1,hR],by linarith only [hx.2,hR]⟩
  have hPos (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ J) : 0 < (m t e).im :=
    (div_pos_iff_of_pos_right Real.pi_pos).mp (hc.trans_le (hPhys t ht e he).1)
  have hW (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ J) : 0 < ((e : ℂ)+(t : ℂ)*m t e).im := by
    rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
    exact mul_pos ht.1 (hPos t ht e he)
  have hRep (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ J) :
      F t e = spectralMeasureFreeCDFAt μ t (e : ℂ) (m t e) :=
    freeSpectralMeasureLaw_CDF_eq_physical μ ht.1 (hW t ht e he) (hPhys t ht e he).2.2.2
  have hPosTime (e : ℝ) (he : e ∈ J) : ContinuousOn (fun t => m t e) S :=
    hC.comp' (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,he⟩)
  have hDer (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ J) :
      HasDerivAt (F t) ((m t e).im/Real.pi) e := by
    have hC₀ : ContinuousOn (fun x : ℝ => m t x) J :=
      hC.comp' (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht,hx⟩)
    have h := hasDerivAt_spectralMeasureFreeCDFAt_real μ he (isOpen_Ioo.mem_nhds he) ht.1
      (hC₀ e he) (hW t ht e he) (fun x hx => (hPhys t ht x hx).2.2.1.symm)
    exact h.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds he)
      (fun x hx => hRep t ht x hx))
  have hAtZero : F 0 = fun x => μ.real (Iic x) := by
    funext e
    change (freeSpectralMeasureLaw μ 0).real (Iic e) = _
    rw [freeSpectralMeasureLaw_zero]
  have hGlobal (t : ℝ) : Monotone (F t) := fun x y hxy =>
    measureReal_mono (Iic_subset_Iic.mpr hxy) (measure_ne_top (freeSpectralMeasureLaw μ t) _)
  have hMon (t : ℝ) (ht : t ∈ Icc 0 T) :
      ContinuousOn (F t) I ∧ ∀ x ∈ I, ∀ y ∈ I, x ≤ y → c*(y-x) ≤ F t y-F t x := by
    rcases lt_or_eq_of_le ht.1 with hPos₀|hZero
    · have ht : t ∈ S := ⟨hPos₀,ht.2⟩
      have hF : ContinuousOn (F t) I := fun x hx =>
        (hDer t ht x (hI hx)).continuousAt.continuousWithinAt
      have hF' : DifferentiableOn ℝ (F t) (interior I) := fun x hx =>
        (hDer t ht x (hI (interior_subset hx))).differentiableAt.differentiableWithinAt
      refine ⟨hF,(convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hF hF' ?_⟩
      intro x hx
      rw [(hDer t ht x (hI (interior_subset hx))).deriv]
      exact (hPhys t ht x (hI (interior_subset hx))).1
    · subst t
      rw [hAtZero]
      exact ⟨hDensityC,hDensityGrow⟩
  have hRepE (t : ℝ) (ht : t ∈ Icc 0 T) :
      F t E = spectralMeasureFreeCDFAt μ t (E : ℂ) (m t E) := by
    rcases lt_or_eq_of_le ht.1 with hS₀|hZero
    · exact hRep t ⟨hS₀,ht.2⟩ E (hI hE)
    · subst t
      rw [hAtZero]
      exact (spectralMeasureFreeCDFAt_zero_real_eq_measureReal_Iic μ E (m 0 E)).symm
  obtain ⟨hLoc,hZeroLim⟩ := mixedClassicalLocation_mem_Ioo_and_rank_near_initial μ hT hD hR hc hAtom
    (hPosTime E (hI hE))
    (fun t ht => ⟨hPos t ht E (hI hE),(hPhys t ht E (hI hE)).2.1,(hPhys t ht E (hI hE)).2.2.1⟩)
    hRepE (fun t _ => hGlobal t) (fun t ht => (hMon t ht).1) (fun t ht => (hMon t ht).2)
    (q := 0) (by simpa only [abs_zero,zero_add] using hScale)
  have hBundle (t : ℝ) (ht : t ∈ Icc 0 T) :
      γ t ∈ Ioo (E-R) (E+R) ∧ F t (γ t) = μ.real (Iic E) ∧
        |γ t-E| ≤ 2*D*Real.sqrt t/c := by
    simpa only [add_zero,abs_zero,zero_add,γ] using hLoc t ht
  have hWin (t : ℝ) (ht : t ∈ S) : γ t ∈ J :=
    hI (Ioo_subset_Icc_self (hBundle t (Ioc_subset_Icc_self ht)).1)
  obtain ⟨hZero,hLim⟩ := hZeroLim rfl
  have hStart : γ 0 = E := by simpa only [add_zero,γ] using hZero
  have hStartLimit : Tendsto γ (𝓝[S] 0) (𝓝 (γ 0)) := by
    rw [hStart]
    simpa only [add_zero,γ] using hLim
  refine ⟨hStart,hBundle,?_⟩
  apply exists_mixed_center_velocity_closed_time μ hT hWin hC
    (fun t ht e he => ⟨hPos t ht e he,(hPhys t ht e he).2.2.1⟩)
    (fun t ht => (hRep t ht _ (hWin t ht)).symm.trans (hBundle t (Ioc_subset_Icc_self ht)).2.1)
    hStartLimit hR hB
  simpa only [hStart] using hPole

end LevyProbe
