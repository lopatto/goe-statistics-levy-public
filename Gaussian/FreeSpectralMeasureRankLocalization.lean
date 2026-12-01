module

public import Gaussian.FreeSpectralMeasureBulkTimeEnergy
public import Gaussian.CanonicalMixedCenterRate

/-! The canonical free quantile of any local initial energy stays in its own bulk window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The local initial mass and real CDF control fix the full CDF rank,
and the same physical branch gives the time-zero and positive-time densities. -/
theorem freeSpectralMeasureLaw_rankLocalization_of_initialPoles
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {T E R r K V B c₀ : ℝ}
    (hT : 0 ≤ T) (hR : 0 < R) (hr : Real.sqrt T < r)
    (hK : 0 < K) (hV : 0 ≤ V) (hB : 0 ≤ B) (hc₀ : 0 < c₀) (hAtom : μ {E} = 0) :
    let J := Ioo (E-2*R) (E+2*R)
    let F := fun t e => (freeSpectralMeasureLaw μ t).real (Iic e)
    let c := min c₀ (K/(2*Real.pi))
    let D := V/Real.pi
    let γ := fun t => classicalSpectralLocation (F t) (μ.real (Iic E))
    2*D*Real.sqrt T < c*R →
    (∀ e ∈ J, ∃ ρ ≥ c₀, HasDerivAt (fun x => μ.real (Iic x)) ρ e) →
    (∀ e ∈ J, ∀ w : ℂ, 0 < w.im → |w.re-e| ≤ Real.sqrt T →
      (spectralMeasureStieltjes μ w).im ≤ V ∧ ‖∫ x, (spectralCauchyKernel w x)^2 ∂μ‖ ≤ B ∧
      ∀ y ∈ Ioc (0 : ℝ) r, K*y ≤ μ.real (Icc (w.re-y) (w.re+y))) →
    γ 0 = E ∧
    (∀ t ∈ Icc 0 T, γ t ∈ Ioo (E-R) (E+R) ∧ F t (γ t) = μ.real (Iic E) ∧
      |γ t-E| ≤ 2*D*Real.sqrt t/c) ∧
    (∀ t ∈ Icc 0 T, ∀ e ∈ J, ∃ ρ ≥ c, HasDerivAt (F t) ρ e) ∧
    ∃ rate : ℝ → ℝ, ContinuousOn rate (Icc 0 T) ∧
      (∀ t ∈ Ioc 0 T, rate t = (freeSpectralMeasureStieltjes μ t (γ t : ℂ)).re) ∧
      ContinuousOn γ (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (-rate t) (Icc 0 T) t := by
  intro J F c D γ hScale hInit hPole
  let S := Ioc (0 : ℝ) T
  let I := Icc (E-R) (E+R)
  let m := fun (t e : ℝ) => freeSpectralMeasureStieltjes μ t (e : ℂ)
  have hc : 0 < c := lt_min hc₀ (by positivity)
  have hJ : IsOpen J := isOpen_Ioo
  have hI : I ⊆ J := fun x hx => ⟨by linarith only [hx.1,hR],by linarith only [hx.2,hR]⟩
  have hMass (e : ℝ) (he : e ∈ J) (x : ℝ) (hx : |x-e| ≤ Real.sqrt T) (y : ℝ)
      (hy : y ∈ Ioo (0 : ℝ) r) : K*y ≤ μ.real (Icc (x-y) (x+y)) :=
    (hPole e he (⟨x,1⟩ : ℂ) zero_lt_one hx).2.2 y ⟨hy.1,hy.2.le⟩
  obtain ⟨hJoint,hPhys⟩ := freeSpectralMeasureLaw_bulk_timeEnergy μ hK hr hJ hMass
  have hBnd (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ J) : (m t e).im/Real.pi ≤ D := by
    obtain ⟨hLow,hFix,_,_⟩ := hPhys t ht e he
    have hPos : 0 < (m t e).im := (half_pos hK).trans_le hLow
    let w := (e : ℂ)+(t : ℂ)*m t e
    have hw : 0 < w.im := by
      simp only [w,Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
      exact mul_pos ht.1 hPos
    have hMove : |w.re-e| ≤ Real.sqrt T := by
      simp only [w,Complex.add_re,Complex.ofReal_re,add_sub_cancel_left]
      exact ((Complex.abs_re_le_norm _).trans (norm_subordination_shift_le_sqrt μ ht.1
        (by simp : 0 ≤ (e : ℂ).im) hPos hFix)).trans (Real.sqrt_le_sqrt ht.2)
    have hB := (hPole e he w hw hMove).1
    change spectralMeasureStieltjes μ w = m t e at hFix
    rw [hFix] at hB
    exact div_le_div_of_nonneg_right hB Real.pi_pos.le
  have hPosFloor (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ J) :
      c ≤ (m t e).im/Real.pi := calc
    c ≤ K/(2*Real.pi) := min_le_right _ _
    _ = (K/2)/Real.pi := by rw [div_div]
    _ ≤ (m t e).im/Real.pi := div_le_div_of_nonneg_right (hPhys t ht e he).1 Real.pi_pos.le
  have hState (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (e : ℝ) (he : e ∈ J) :
      ∃ ρ ≥ c, HasDerivAt (F t) ρ e := by
    rcases eq_or_lt_of_le ht.1 with heq|hPos
    · subst t
      obtain ⟨ρ,hρ,hDer⟩ := hInit e he
      exact ⟨ρ,(min_le_left _ _).trans hρ,by simpa only [F,freeSpectralMeasureLaw_zero] using hDer⟩
    · exact ⟨_,hPosFloor t ⟨hPos,ht.2⟩ e he,(hPhys t ⟨hPos,ht.2⟩ e he).2.2.2⟩
  have hDer (e : ℝ) (he : e ∈ J) : HasDerivAt (fun x => μ.real (Iic x))
      (deriv (fun x => μ.real (Iic x)) e) e ∧ c ≤ deriv (fun x => μ.real (Iic x)) e := by
    obtain ⟨ρ,hρ,hD⟩ := hInit e he
    rw [hD.deriv]
    exact ⟨hD,(min_le_left _ _).trans hρ⟩
  have hCont : ContinuousOn (fun x => μ.real (Iic x)) I :=
    fun x hx => (hDer x (hI hx)).1.continuousAt.continuousWithinAt
  have hGrowth (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) (hxy : x ≤ y) :
      c*(y-x) ≤ μ.real (Iic y)-μ.real (Iic x) :=
    (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hCont
      (fun z hz => (hDer z (hI (interior_subset hz))).1.differentiableAt.differentiableWithinAt)
      (fun z hz => (hDer z (hI (interior_subset hz))).2) x hx y hy hxy
  have hBall (w : ℂ) (hw : w ∈ Metric.ball (E : ℂ) R ∩ {z : ℂ | 0 < z.im}) :
      ‖∫ x, (spectralCauchyKernel w x)^2 ∂μ‖ ≤ B := by
    have hClose : |w.re-E| < R := by
      have h := (Complex.abs_re_le_norm (w-(E:ℂ))).trans_lt
        (by simpa only [Metric.mem_ball,dist_eq_norm] using hw.1)
      simpa only [Complex.sub_re,Complex.ofReal_re] using h
    have he : w.re ∈ J := by
      obtain ⟨hL,hH⟩ := abs_lt.mp hClose
      exact ⟨by linarith only [hL,hR],by linarith only [hH,hR]⟩
    exact (hPole w.re he w hw.2 (by simp)).2.1
  obtain ⟨h0,hγ,hRate⟩ := exists_freeSpectralMeasureLaw_classical_center_rate μ hT hR hc
    (div_nonneg hV Real.pi_pos.le) hB hScale hAtom hCont hGrowth hJoint
    (fun t ht e he => ⟨hPosFloor t ht e he,hBnd t ht e he,(hPhys t ht e he).2.1,(hPhys t ht e he).2.2.1⟩) hBall
  obtain ⟨rate,hRateC,hRateSpec,_,hγC,hγD⟩ := hRate
  exact ⟨h0,hγ,hState,rate,hRateC,hRateSpec,hγC,hγD⟩

end LevyProbe
