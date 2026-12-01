module

public import Gaussian.FreeSpectralMeasureRankLocalization
public import Gaussian.InterpolationRigidityFromTrace
public import Gaussian.InterpolationPhysicalTraceFloor

/-! The physical local law gives the genuine fixed-rank particle comparison. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The full-left canonical free quantile of an initial bulk rank stays in
the trace window, so the exact Cauchy-count error brackets the particle. -/
theorem abs_interpolationRank_sub_canonicalLocation_le_of_localLaw
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hSort : Monotone x) (i : Fin n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {p E T s R r c₀ K U P η Y B C a e : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) T) (hR : 0 < R) (hr : Real.sqrt T < r)
    (hc₀ : 0 < c₀) (hK : 0 < K) (hU : 0 ≤ U) (hP : 0 ≤ P) (hη : 0 < η)
    (hY : 2*η ≤ Y) (hB : 0 ≤ B) (he : 0 < e) (heR : e ≤ R)
    (hAtom : μ {E} = 0) (hRank : μ.real (Iic E) = ((i : ℝ)+p)/(n : ℝ)) :
    let J := Ioo (E-2*R) (E+2*R)
    let c := min c₀ (K/(2*Real.pi))
    let γ := fun t => classicalSpectralLocation (fun y => (freeSpectralMeasureLaw μ t).real (Iic y))
      (((i : ℝ)+p)/(n : ℝ))
    2*(U/Real.pi)*Real.sqrt T < c*R → a < c*e →
    4*η*(2*U+B/η)+3*(B/Real.pi)*Real.log (Y/η)+(2*C+s/Y)/(Real.pi*Y)+s/(2*Real.pi*Y^2) ≤ a →
    (∀ y ∈ J, ∃ ρ ≥ c₀, HasDerivAt (fun v => μ.real (Iic v)) ρ y) →
    (∀ y ∈ J, ∀ w : ℂ, 0 < w.im → |w.re-y| ≤ Real.sqrt T →
      (spectralMeasureStieltjes μ w).im ≤ U ∧ ‖∫ z, (spectralCauchyKernel w z)^2 ∂μ‖ ≤ P ∧
      ∀ a ∈ Ioc (0 : ℝ) r, K*a ≤ μ.real (Icc (w.re-a) (w.re+a))) →
    (∀ y ∈ J, ∀ j, |x j-y| ≤ C) →
    (∀ y ∈ J, ∀ᵐ v ∂μ, |v-y| ≤ C) →
    (∀ y ∈ J, ∀ h ∈ Icc η Y, let z := (y : ℂ)+(h : ℂ)*Complex.I
      ‖stieltjesVector x z-freeSpectralMeasureStieltjes μ s z‖ ≤ B/h) →
    γ 0 = E ∧ |x i-γ s| ≤ e := by
  intro J c γ hScale hSmall hBudget hDer hPole hSupport hRef hTrace
  have hT : 0 ≤ T := hs.1.trans hs.2
  have hc : 0 < c := lt_min hc₀ (by positivity)
  obtain ⟨hZero,hPosition,hD,_⟩ :=
    freeSpectralMeasureLaw_rankLocalization_of_initialPoles μ hT hR hr hK hU hP hc₀ hAtom
      hScale hDer hPole
  rw [hRank] at hZero hPosition
  obtain ⟨hPos,hAt,_⟩ := hPosition s hs
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp' : ((i : ℝ)+p)/(n : ℝ) ∈ Icc ((i : ℝ)/(n : ℝ)) (((i : ℝ)+1)/(n : ℝ)) :=
    ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right hp.1) hN.le,
      div_le_div_of_nonneg_right (by linarith only [hp.2]) hN.le⟩
  have hSub : Icc (γ s-e) (γ s+e) ⊆ J := fun y hy =>
    ⟨by linarith only [hy.1,hPos.1,heR],by linarith only [hy.2,hPos.2,heR]⟩
  have hIm (y : ℝ) (hy : y ∈ J) :
      (freeSpectralMeasureStieltjes μ s ((y : ℂ)+(η : ℂ)*Complex.I)).im ≤ U := by
    refine (interpolationPhysicalTrace_im_bounds μ hs.1 hη (H := η+Real.sqrt s)
      (c := 0) (C := U) le_rfl ?_).2
    intro w hw hW _
    exact ⟨(spectralMeasureStieltjes_im_pos μ hw).le,(hPole y hy w hw
      (hW.trans (Real.sqrt_le_sqrt hs.2))).1⟩
  refine ⟨hZero,?_⟩
  exact abs_interpolationRank_sub_classicalLocation_le_of_trace hn x hSort i μ (freeSpectralMeasureLaw μ s)
    hs.1 (fun z hz => (freeSpectralMeasureLaw_stieltjes μ hs.1 hz).symm) hp' he hc hη hY hB hSmall hBudget
    hAt (fun y hy => hD s hs y (hSub hy)) (fun y hy => hSupport y (hSub hy))
    (fun y hy => hRef y (hSub hy)) (fun y hy => hIm y (hSub hy)) (fun y hy => hTrace y (hSub hy))

end LevyProbe
