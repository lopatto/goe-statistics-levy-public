module

public import Gaussian.InterpolationRankRigidityFromLocalLaw
public import Gaussian.InterpolationInitialCDFScaledBulk
public import Gaussian.LSYInterpolationRigidityMargins

/-! LSY (A.59) at the true rank of every retained central label. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- On a single trace and support event, each rank in the shrunken
initial bulk is close to the canonical free quantile throughout the time window. -/
theorem lsy_interpolationActualRank_rigidity_of_localLaw
    {n : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    {v : Fin n → ℝ} (hv : Monotone v) {X : ℝ → Fin n → ℝ}
    {q q' a G b L t₀ T r K U P η Y B C e ε₀ : ℝ}
    (hq : q < q') (hq' : q' < 1) (ha : 0 < a) (hG : 0 < G)
    (hL : 0 < L) (hb : b < (1-q')*a*G) (hT : 0 ≤ T) (hTime : T ≤ t₀)
    (hEnds : ψ lo ≤ -(a*G) ∧ a*G ≤ ψ hi)
    (hMatch : ∀ i ∈ Icc lo hi, |v i-ψ i| ≤ b)
    (hDer : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), HasDerivAt ψ (deriv ψ x) x ∧
      0 < deriv ψ x ∧ deriv ψ x ≤ L/(n : ℝ))
    (hRoot : Real.sqrt T < r) (hK : 0 < K) (hU : 0 ≤ U) (hP : 0 ≤ P)
    (hη : 0 < η) (hY : 2*η ≤ Y) (hB : 0 ≤ B) (he : 0 < e) :
    let R := (q'-q)*a/4*G
    let c := min (1/L) (K/(2*Real.pi))
    let J := Icc (q'*ψ lo) (q'*ψ hi)
    let μ := interpolationReferenceMeasure p lo hi ψ v
    let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp.1 hp.2 h hψ v
    let γ := fun (s : ℝ) (i : Fin n) => classicalSpectralLocation
      (fun y => (freeSpectralMeasureLaw μ s).real (Iic y)) (((i : ℝ)+p)/(n : ℝ))
    2*(U/Real.pi)*Real.sqrt T < c*R → ε₀ < c*e → e ≤ R →
    (∀ s ∈ Icc (0 : ℝ) T,
      4*η*(2*U+B/η)+3*(B/Real.pi)*Real.log (Y/η)+(2*C+s/Y)/(Real.pi*Y)+s/(2*Real.pi*Y^2) ≤ ε₀) →
    (∀ E ∈ J, ∀ w : ℂ, 0 < w.im → |w.re-E| ≤ Real.sqrt t₀ →
      (spectralMeasureStieltjes μ w).im ≤ U ∧ ‖∫ z, (spectralCauchyKernel w z)^2 ∂μ‖ ≤ P ∧
      ∀ y ∈ Ioc (0 : ℝ) r, K*y ≤ μ.real (Icc (w.re-y) (w.re+y))) →
    (∀ s ∈ Icc (0 : ℝ) T, Monotone (X s)) →
    (∀ s ∈ Icc (0 : ℝ) T, ∀ E ∈ J, ∀ j, |X s j-E| ≤ C) →
    (∀ E ∈ J, ∀ᵐ v ∂μ, |v-E| ≤ C) →
    (∀ s ∈ Icc (0 : ℝ) T, ∀ E ∈ J, ∀ y ∈ Icc η Y, let z := (E : ℂ)+(y : ℂ)*Complex.I
      ‖stieltjesVector (X s) z-freeSpectralMeasureStieltjes μ s z‖ ≤ B/y) →
    ∀ i ∈ Icc lo hi, ψ i ∈ Icc (q*ψ lo) (q*ψ hi) →
      γ 0 i = ψ i ∧ ∀ s ∈ Icc (0 : ℝ) T, |X s i-γ s i| ≤ e := by
  intro R c J μ hProb γ hRate hSmall heR hBudget hPole hSort hBound hMeasure hTrace i hIndex hE
  let _ : IsProbabilityMeasure μ := hProb
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  obtain ⟨hR,hWin,hE'⟩ := lsy_scaledBulkWindow_buffer hq ha hG hEnds.1 hEnds.2 hE
  have hL₀ := hMatch lo ⟨le_rfl,h.le⟩
  have hL₁ := hMatch hi ⟨h.le,le_rfl⟩
  have hb' : b < (1-q')*(a*G) := by simpa only [mul_assoc] using hb
  obtain ⟨hInit,hRank⟩ := interpolationReference_initialCDF_scaledBulk hp.1 hp.2 h hψ hC hS hv
    (mul_pos ha hG) hq' hL hb' hDer hEnds hL₀ hL₁
  obtain ⟨hAtom,hRank⟩ := hRank i hIndex hE'
  have hApply (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :=
    abs_interpolationRank_sub_canonicalLocation_le_of_localLaw hn (X s) (hSort s hs) i μ hp hs hR hRoot
      (by positivity : 0 < 1/L) hK hU hP hη hY hB he heR hAtom hRank
      hRate hSmall (hBudget s hs)
      (fun e he => (hInit e (hWin he)).2)
      (fun e he w hw hW => hPole e (Ioo_subset_Icc_self (hWin he)) w hw (hW.trans (Real.sqrt_le_sqrt hTime)))
      (fun e he => hBound s hs e (Ioo_subset_Icc_self (hWin he)))
      (fun e he => hMeasure e (Ioo_subset_Icc_self (hWin he)))
      (fun e he => hTrace s hs e (Ioo_subset_Icc_self (hWin he)))
  exact ⟨(hApply 0 ⟨le_rfl,hT⟩).1,fun s hs => (hApply s hs).2⟩

end LevyProbe
