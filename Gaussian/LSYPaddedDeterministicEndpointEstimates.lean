module

public import Gaussian.LSYPaddedBothEndpointTests
public import Gaussian.LSYPaddedDeterministicEndpointLaw

/-! The original padding error for the deterministic sequence of matrix laws. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The exact affine startup observations differ from the fixed enlarged
matrix laws by the LSY v4 error, for every sufficiently large size.
The native and GOE starting arrays are observed from one joint carrier. -/
theorem eventually_lsy_padded_deterministic_endpoint_tests
    {δ A ω₀ ω₁ q ξ D : ℝ} (hδ : 0 < δ) (hA : 1 < A)
    (hω₀ : ω₀ ≤ 1) (hω₁ : ω₁ < ω₀/3) (hξ : 0 < ξ) (hξq : ξ < q)
    (hqδ : q ≤ δ) (hq₀ : q ≤ ω₀/2) (hD : 0 ≤ D)
    {k : ℕ} {F : (Fin k → ℝ) → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L F)
    {S B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) (hSupport : ∀ v i, S < |v i| → F v = 0) :
    let rho := semicircleDensity 0
    let C := max (A+3) 5
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g s τ h : ℝ), 0 < s → τ ≤ 1 →
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      let N := ((n+1:ℕ):ℝ)
      let σ := ((2*n+1:ℕ):ℝ)^(ω₁-1)
      ‖u‖ ≤ N^A → s+h = τ → 0 < h → h ≤ 2*N^(ω₁-1) → dysonPaddedEnergyScale n*h = σ →
      N^δ*g ≤ τ → τ ≤ N^(-δ)*G^2 →
      ∀ ix iy : Fin (n+1), let E := freeClassicalLocation u τ ix
      |E| ≤ G/8 →
      let center : Bool → Fin (n+1) := fun b => if b then ix else iy
      let ν := lsyPaddedEndpointLaw u s σ center (2*N^(C+200)) (N^5)
      let error := 3^k*(L:ℝ)*(2*rho)*N^(q*(k:ℝ)-99)+(1+(2:ℝ)^k)*B*2*N^((k:ℝ)-D)
      ‖factorialTest (gaussianFrom u τ) E rho F-
        factorialTest (ν true) (dysonPaddedEnergyScale n*E) rho F‖ ≤ error ∧
      ‖factorialTest (gaussianMixture (goe (n+1)) h) 0 rho F-
        factorialTest (ν false) 0 rho F‖ ≤ error := by
  intro rho C
  refine (eventually_lsy_padded_both_endpoint_tests hδ hA hω₀ hω₁ hξ hξq hqδ hq₀ hD hLip hB hSupport).mono ?_
  intro n hBoth u G g s τ h hs hτ hG hG₁ hg hReg hDiag N σ hu hSum hh hh₁ hScale hτL hτU ix iy E hE center ν error
  let t : Icc (0:ℝ) ((1:ℝ≥0):ℝ) := ⟨h,hh.le,by change h ≤ 1; linarith only [hs,hτ,hSum]⟩
  obtain ⟨Q,hQ,R,hClock,hX,hY,_⟩ := exists_lsy_padded_endpoint_carrier_at_nominal_clock u center
    (B:=A) hs hτ hSum hh hScale
  letI : IsProbabilityMeasure Q := hQ
  have hTime : s+t.val = τ := hSum
  have hs₁ : s ≤ 1 := by linarith only [hτ,hh,hSum]
  unfold lsyPaddedBothEndpointTestBoundAt at hBoth
  have hRaw := hBoth u G g s hs₁ hG hG₁ hg hReg hDiag hu ix iy t hh₁
    (by rwa [hTime]) (by rwa [hTime]) (by rwa [hTime]) Q hQ R (by rwa [hTime]) hY
  have hν (b : Bool) : DysonPaddedPairWindow.normalizedEndpointMatrixLaw
      ((gaussianFrom u s).prod (goe (n+1))) Q center (2*N^(C+200)) (N^5)
      dysonPaddedMatrixStarts 0 b t = ν b := by
    rw [normalizedEndpointMatrixLaw_eq_lsyPaddedEndpointLaw, hClock]
  dsimp only at hRaw
  rw [hTime, hν true, hν false] at hRaw
  exact hRaw

end LevyProbe
