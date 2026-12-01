module

public import Gaussian.ShortRangeNativeClosedWindowForces
public import Gaussian.ShortRangeNativeOmissionPower

/-! An exact native force constant gives an error smaller than the microscopic scale. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- Each contribution to the integrated omitted force has a strict
power reserve once the number and range of omitted ranks are fixed. -/
def ShortRangeNativeOmissionReserves (ω₁ ωA ωℓ ωref ξ : ℝ) : Prop :=
  ω₁+ωA+ξ < ωref ∧ ω₁+ξ < ωℓ ∧ ω₁+ξ < (1+ωref)/4

/-- The exact omission constant can be reused without replacing the
selected variance, reference window, or sample paths. -/
theorem exists_eventually_shortRange_native_exactOmission_power
    {κ c P b Cgap C A ω₁ ωA ωℓ ωref ξ : ℝ}
    (hc : 0 < c) (hP : 0 ≤ P) (hb : 0 < b) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ power : ℝ, (ShortRangeNativeOmissionReserves ω₁ ωA ωℓ ωref ξ → 0 < power) ∧
      ∀ᶠ n : ℕ in atTop, ∀ G t₀ T omission : ℝ, 0 ≤ T → T ≤ 10*(n:ℝ)^ω₁/n →
        ShortRangeNativeOmissionBudget n κ c P b Cgap C A G t₀ ωref ξ ωℓ ωA omission →
        ShortRangeNativeOmissionReserves ω₁ ωA ωℓ ωref ξ →
        T*omission ≤ (n:ℝ)^(-1-power) := by
  by_cases hSlack : ShortRangeNativeOmissionReserves ω₁ ωA ωℓ ωref ξ
  · let Cforce := 9*C^2+6*C+1+(P*C/b)+2*(P/(b*Real.pi))*(1+C/c)/c
    have hCforce : 0 ≤ Cforce := by dsimp only [Cforce]; positivity
    obtain ⟨power,hPower,hEventually⟩ := exists_eventually_shortRange_native_omission_power
      hSlack.1 hSlack.2.1 hSlack.2.2 hCforce hA
    refine ⟨power,fun _ => hPower,?_⟩
    filter_upwards [hEventually] with n hn G t₀ T omission hT hClock hExact _
    obtain ⟨ω,hOrder,_,hSmooth,hGf,_,_,rfl⟩ := hExact
    exact hn _ T ω hGf hT hOrder hSmooth hClock
  · exact ⟨1,fun h => (hSlack h).elim,Filter.Eventually.of_forall fun _ _ _ _ _ _ _ _ h => (hSlack h).elim⟩

end LevyProbe
