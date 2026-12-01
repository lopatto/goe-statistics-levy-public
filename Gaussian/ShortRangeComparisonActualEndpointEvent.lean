module

public import Gaussian.ShortRangeComparisonHomogenizationEvent
public import Gaussian.ShortRangeComparisonEndpointSynthesis
public import Gaussian.ShortRangeHomogenizationFailureBudget

/-! The actual all-rank homogenization event after squared time averaging. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set MeasureTheory
open scoped ENNReal NNReal

namespace LevyProbe

/-- Combining the actual late-time row bounds and the common long
squared averages gives the original Borel homogenization event for all
eligible sources, rows and endpoint times. -/
theorem exists_shortRange_actual_endpoint_event_of_normalized_averages
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 2 ≤ n) {last : ℝ}
    (path : Ω → ShortRangeParticlePath n 0 last) (hPath : Measurable path)
    (position : ℝ → Ω → Fin n → ℝ) (left right ell : ℕ)
    (sources : Finset (Fin n)) (origin : ℝ)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {ρlo : ℝ} (hρlo : 0 < ρlo) (hDensityLo : ρlo ≤ (density:ℝ))
    {ω₁ ε₂ δ η K R peak tail longPeak avgConstant power D : ℝ}
    (hε₂ : 0 < ε₂) (hε₂₁ : ε₂ < ω₁) (hSize : 6 ≤ (n:ℝ)^ε₂)
    (hη : 0 ≤ η) (hGrowth : 17*η ≤ ε₂/4) (hδ : 2*ε₂ ≤ δ) (hK : 1 ≤ K)
    (hR : 0 ≤ R) (hRguard : 2*R ≤ (n:ℝ)^(ε₂/2))
    (hPeak : 0 ≤ peak) (hTail : 0 ≤ tail) (hLong : 0 ≤ longPeak)
    (hAvg : 0 ≤ avgConstant) (hPower : 0 ≤ power) (hPowerSize : power ≤ 21*(n:ℝ)^(-δ))
    (good : Set Ω) (hGood : MeasurableSet good)
    (hDistinct : ∀ ω ∈ good, path ω ∈ shortRangeDistinctParticlePaths n 0 last)
    (hPosition : ∀ ω ∈ good, ∀ t : Icc (0:ℝ) last, position t.val ω = path ω t) :
    let N := (n:ℝ)
    let G := N^η
    let t₁ := N^(ω₁-1)
    let t₂ := N^(-ε₂)*t₁
    let radius := ⌈N^(ω₁-ε₂/2)⌉₊
    let U (ω : Ω) := shortRangeRatePathKernel (shortRangeParticleRatePath left right ell N⁻¹ (path ω))
    let mesh := (N*(density:ℝ))⁻¹
    let meshConstant := ρlo⁻¹
    let grid := flatParticleGrid (n := n) origin mesh
    let C := (truncatedCauchyTimeDerivativeConstant density +
      6*Real.exp (2*(density:ℝ)*(Real.pi+1))*Real.pi⁻¹)/(Real.pi*(density:ℝ))^2
    let Cclock := ((density:ℝ)/Real.pi)*
      (36*Real.exp (2*(Real.pi+1))+(8*Real.pi+2)*Real.exp 2)/(Real.pi*(density:ℝ))^2
    let referencePeak := 6*meshConstant*Real.exp (2*(Real.pi+1))/(Real.pi^2*ρlo)
    let ζ (t : ℝ) (i j : Fin n) := mesh*truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff (grid i-grid j)
    let C₁ := 10*Real.pi*Real.sqrt 2*K^2
    let C₂ := 8*K^2*(1+K)+8*K^2
    let q := ENNReal.ofReal (N^(-(D+4)))
    let avgError := avgConstant*power/(N*t₁)^2
    let error := (C₁*Real.sqrt 21+C₂)*N^(-ε₂/4)/(N*t₁)
    radius ≤ ell/10 → 2*t₁ ≤ last →
    t₁+t₂ ≤ (cutoff:ℝ) → (density:ℝ)*(t₁+t₂) ≤ (cutoff:ℝ) →
    meshConstant ≤ K → C ≤ K → Cclock ≤ K → tail ≤ K →
    R ≤ G^3 → peak ≤ K*G^2 → avgConstant ≤ K^2*G^18 →
    2*longPeak+referencePeak ≤ K*G^2 →
    P goodᶜ ≤ q →
    (∀ source ∈ sources, ∀ i : Fin n, Nat.dist i.val source.val ≤ ell/5 →
      P (good ∩ {ω | avgError <
        (∫ t in (t₁/2)..(2*t₁), (U ω 0 t i source-ζ t i source)^2)/(2*t₁-t₁/2)}) ≤ q+q/(2:ℝ≥0∞)⁻¹) →
    (∀ ω ∈ good, ∀ source ∈ sources, ∀ row : Fin n, Nat.dist row.val source.val ≤ ell/10 →
      ∀ T ∈ Icc (t₁-t₂) (t₁+t₂), ∀ u ∈ Icc (T-2*t₂) (T-t₂), ∀ j,
        U ω u T row j ≤ peak/(N*(T-u))) →
    (∀ ω ∈ good, ∀ source ∈ sources, ∀ row : Fin n, Nat.dist row.val source.val ≤ ell/10 →
      ∀ T ∈ Icc (t₁-t₂) (t₁+t₂), ∀ u ∈ Icc (T-2*t₂) (T-t₂), ∀ j,
        R*(N*(T-u)) < (Nat.dist row.val j.val:ℝ) →
        U ω u T row j ≤ tail*(N*(T-u))/(Nat.dist row.val j.val:ℝ)^2) →
    (∀ ω ∈ good, ∀ source ∈ sources, ∀ u ∈ Icc (t₁/2) (2*t₁), ∀ j,
      U ω 0 u j source ≤ longPeak/(N*u)) →
    ∃ A : Set Ω, MeasurableSet A ∧ A ⊆ good ∧ P Aᶜ ≤ ENNReal.ofReal (N^(-D)) ∧
      ∀ ω ∈ A, ∀ source ∈ sources, ∀ row : Fin n, Nat.dist row.val source.val ≤ ell/10 →
        ∀ T ∈ Icc (t₁-t₂) (t₁+t₂), |U ω 0 T row source-ζ t₁ row source| ≤ error := by
  intro N G t₁ t₂ radius U mesh meshConstant grid C Cclock referencePeak ζ C₁ C₂ q avgError error
    hRadius hLast hCutoffT hClock hMeshK hCK hClockK hTailK hRK hPeakK hAvgK hFarK
    hGoodProb hSections hUpeak hUtail hLongPeak
  have hN : 1 < N := by unfold N; exact_mod_cast (show 1<n from hn)
  have hN₀ := zero_lt_one.trans hN
  have h₁ : 0 < t₁ := Real.rpow_pos_of_pos hN₀ _
  have hScale : 0 ≤ N⁻¹ := inv_nonneg.mpr hN₀.le
  obtain ⟨A,hA,hSubset,hProb,hEnd⟩ := exists_shortRange_actual_homogenization_event_of_averages P
    path hPath left right ell hScale sources origin mesh hDensity hCutoff h₁ hLast hRadius good hGood hGoodProb
    hSections
    (fun ω hw source hs row hRow T hT hAverage =>
      abs_shortRange_actual_endpoint_le_native_power_of_average path ω (hDistinct ω hw) position
        (hPosition ω hw) left right ell row source origin hDensity hCutoff hρlo hDensityLo hN hε₂ hε₂₁ hSize
        hη hGrowth hδ hK hR hRguard hPeak hTail hLong hAvg hPower hPowerSize hT hLast hCutoffT hClock
        hMeshK hCK hClockK hTailK hRK hPeakK hAvgK hFarK
        (hUpeak ω hw source hs row hRow T hT) (hUtail ω hw source hs row hRow T hT) hAverage
        (hLongPeak ω hw source hs))
  exact ⟨A,hA,hSubset,hProb.trans (shortRange_homogenization_failure_budget hn D),hEnd⟩

end LevyProbe
