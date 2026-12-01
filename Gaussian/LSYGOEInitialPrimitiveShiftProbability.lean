module

public import Gaussian.LSYGOEInitialPrimitiveRankGrid
public import Gaussian.LSYNativePrimitiveAmplitudePowers
public import Gaussian.LSYPaddedNativePrimitiveClock

/-! The same cutoff start statistic under either actual GOE marginal. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The pure GOE starting primitive has arbitrarily small power with an
arbitrary-power tail. Its own exact semicircle reference is used for
either parity and for either independent GOE start. -/
theorem eventually_lsy_goe_native_cutoff_shift_bound {β ω₁ θ rExp K D : ℝ}
    (hβ : 0 < β) (hω₁ : 0 < ω₁) (hω₁θ : ω₁ < θ) (hθ₁ : θ ≤ 1/2)
    (hRθ : rExp < θ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let ρ : ℝ≥0 := (semicircleDensity 0).toNNReal
      ∀ (time cutoff : ℝ≥0), N^(ω₁-1) ≤ (time:ℝ) → time ≤ cutoff →
      ∀ R : ℝ, 0 < R → R ≤ K*N^(rExp-1) →
      let F := cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time ρ cutoff)
      ∃ good : Set (UpperEntries (n+1)), MeasurableSet good ∧
        (goe (n+1)).real goodᶜ ≤ N^(-D) ∧ ∀ w ∈ good,
          |∑ i : Fin (n+1), (F (ascendingGOEEigenvalue w i)-F (lsyGOEClassicalLocation i))| ≤ N^β/2 := by
  let ρ : ℝ≥0 := (semicircleDensity 0).toNNReal
  have hρ' : (ρ:ℝ) = semicircleDensity 0 := Real.coe_toNNReal _ (semicircleDensity_nonneg_native 0)
  have hρ : 0 < ρ := by
    change 0 < (ρ:ℝ)
    rw [hρ',semicircleDensity_zero]
    positivity
  let ξ := min β ω₁/2
  have hξ : 0 < ξ := half_pos (lt_min hβ hω₁)
  have hξβ : ξ < β := by unfold ξ; linarith only [min_le_left β ω₁,hβ]
  have hξω : ξ < ω₁ := by unfold ξ; linarith only [min_le_right β ω₁,hω₁]
  have hξθ := hξω.trans hω₁θ
  obtain ⟨C,hC,hGrid⟩ := exists_eventually_lsy_goe_initial_primitive_rank_grid (D:=D) hξ hξθ hθ₁
  have hAmp := (tendsto_add_atTop_nat 1).eventually
    (eventually_lsy_native_cutoff_shift_amplitude_of_grid hρ hξ hξβ hξω hξθ hRθ hK hC.le)
  filter_upwards [hGrid,hAmp] with n hGrid hAmp
  intro N ρ₀ time cutoff ht hCut R hR hRHi F
  obtain ⟨lo,hi,good,hLo,hHi,hGood,hMass,hPoints⟩ := hGrid
  refine ⟨good,hGood,hMass,?_⟩
  intro w hw
  refine hAmp (⟨n/2,by omega⟩ : Fin (n+1)) lo hi hLo hHi time cutoff ht hCut
     R hR hRHi (ascendingGOEEigenvalue w) lsyGOEClassicalLocation
     (ascendingGOEEigenvalue_mono _) (monotone_lsyGOEClassicalLocation (n+1)) ?_
  intro i hi'
  simpa only [hρ'] using hPoints w hw i hi'

/-- Pulling the three scales back from the original padded comparison
gives the same tail for the native GOE profile at that exact clock. -/
theorem eventually_lsy_goe_paddedClock_native_cutoff_shift_bound {β ω₁ θ ωℓ ε D : ℝ}
    (hβ : 0 < β) (hω₁ : 0 < ω₁) (hθ₁ : θ ≤ 1/2)
    (hε : 0 ≤ ε) (hJump : ω₁ < ωℓ) (hRθ : ω₁+ε < θ) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let ρ : ℝ≥0 := (semicircleDensity 0).toNNReal
      let t₁ := M^(ω₁-1)
      let time := (t₁/κ).toNNReal
      let cutoff := ((M^ωℓ*(M*(ρ:ℝ))⁻¹)/κ).toNNReal
      let R := t₁*M^ε/κ
      let F := cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time ρ cutoff)
      ∃ good : Set (UpperEntries (n+1)), MeasurableSet good ∧
        (goe (n+1)).real goodᶜ ≤ N^(-D) ∧ ∀ w ∈ good,
          |∑ i : Fin (n+1), (F (ascendingGOEEigenvalue w i)-F (lsyGOEClassicalLocation i))| ≤ N^β/2 := by
  let ρ : ℝ≥0 := (semicircleDensity 0).toNNReal
  have hρ : 0 < ρ := by
    change 0 < (ρ:ℝ)
    rw [Real.coe_toNNReal _ (semicircleDensity_nonneg_native 0),semicircleDensity_zero]
    positivity
  have hK : 0 ≤ (2:ℝ)^(ω₁+ε) := Real.rpow_nonneg (by norm_num) _
  have hω₁θ : ω₁ < θ := (le_add_of_nonneg_right hε).trans_lt hRθ
  filter_upwards [eventually_lsy_padded_native_primitive_clock hρ hω₁.le hJump hε,
    eventually_lsy_goe_native_cutoff_shift_bound (D:=D) hβ hω₁ hω₁θ hθ₁ hRθ hK] with n hClock hAmp
  intro N M κ ρ₀ t₁ time cutoff R F
  exact hAmp time cutoff hClock.1 hClock.2.1 R hClock.2.2.1 hClock.2.2.2.1

end LevyProbe
