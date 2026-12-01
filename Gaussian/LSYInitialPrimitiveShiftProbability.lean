module

public import Gaussian.LSYInitialPrimitiveRankGrids
public import Gaussian.LSYNativePrimitiveAmplitudePowers

/-! The two full original initial shifts are small on a common measurable event. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace LevyProbe

/-- For every positive β, the true native deformed and GOE starting
statistics are bounded in total by N^β outside an arbitrary-power
exceptional event. The sample's initial rigidity exponent is selected
independently of any later comparison-path rigidity exponent. -/
theorem eventually_lsy_original_native_cutoff_shift_bounds
    {δ A β ω₀ ω₁ rExp K D : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hβ : 0 < β)
    (hω₀ : ω₀ ≤ min 1 (2*δ)) (hω₁ : 0 < ω₁) (hω₁₀ : ω₁ < ω₀/2)
    (hRθ : rExp < ω₀/2) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g s : ℝ),
      0 < G → G < 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      ((n+1:ℕ):ℝ)^δ*g ≤ s → ((n+1:ℕ):ℝ)^(ω₀-1) ≤ s →
      s ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ i₀ : Fin (n+1), freeClassicalLocation u s i₀ = 0 →
      freeDensity u s 0 = semicircleDensity 0 →
      let N := ((n+1:ℕ):ℝ)
      let ρ : ℝ≥0 := ⟨semicircleDensity 0,semicircleDensity_nonneg_native 0⟩
      ∀ (time cutoff : ℝ≥0), N^(ω₁-1) ≤ (time:ℝ) → time ≤ cutoff →
      ∀ R : ℝ, 0 < R → R ≤ K*N^(rExp-1) →
      let F := cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time ρ cutoff)
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X Y : Ω → UpperEntries (n+1)), Measurable X → Measurable Y →
        P.map X = gaussianFrom u s → P.map Y = goe (n+1) →
        ∃ good : Set Ω, MeasurableSet good ∧ P.real goodᶜ ≤ 2*N^(-D) ∧
          ∀ w ∈ good,
            |∑ i : Fin (n+1), (F (ascendingGOEEigenvalue (X w) i)-F (freeClassicalLocation u s i))|+
            |∑ i : Fin (n+1), (F (ascendingGOEEigenvalue (Y w) i)-F (lsyGOEClassicalLocation i))| ≤ N^β := by
  let ρ : ℝ≥0 := ⟨semicircleDensity 0,semicircleDensity_nonneg_native 0⟩
  have hρ : 0 < ρ := by
    change 0 < semicircleDensity 0
    rw [semicircleDensity_zero]
    positivity
  let ξ := min β ω₁/2
  have hξ : 0 < ξ := half_pos (lt_min hβ hω₁)
  have hξβ : ξ < β := by unfold ξ; linarith only [min_le_left β ω₁,hβ]
  have hξω : ξ < ω₁ := by unfold ξ; linarith only [min_le_right β ω₁,hω₁]
  have hξθ : ξ < ω₀/2 := by linarith only [hξω,hω₁,hω₁₀]
  obtain ⟨C,hC,hGrid⟩ := exists_eventually_lsy_initial_primitive_rank_grids hδ hA hξ hξθ hω₀ hω₁₀ hD
  have hAmp := (tendsto_add_atTop_nat 1).eventually
    (eventually_lsy_native_cutoff_shift_amplitude_of_grid hρ hξ hξβ hξω hξθ hRθ hK hC.le)
  filter_upwards [hGrid,hAmp] with n hGrid hAmp
  intro u G g s hG hG₁ hg hReg hsLo hsω₀ hsHi hDiag i₀ hi₀ hρMatch N ρ' time cutoff ht hCut R hR hRHi F
    Ω _ P _ X Y hX hY hLawX hLawY
  obtain ⟨lo,hi,good,hGood⟩ := hGrid u G g s hG hG₁ hg hReg hsLo hsω₀ hsHi hDiag i₀ hi₀ hρMatch
  let E := X ⁻¹' (good true) ∩ Y ⁻¹' (good false)
  refine ⟨E,(hX (hGood true).2.2.1).inter (hY (hGood false).2.2.1),?_,?_⟩
  · have hSet : Eᶜ = (X ⁻¹' (good true)ᶜ) ∪ (Y ⁻¹' (good false)ᶜ) := by
      ext w
      simp [E]
    rw [hSet]
    calc
      _ ≤ P.real (X ⁻¹' (good true)ᶜ)+P.real (Y ⁻¹' (good false)ᶜ) := measureReal_union_le _ _
      _ = (gaussianFrom u s).real (good true)ᶜ+(goe (n+1)).real (good false)ᶜ := by
        rw [← map_measureReal_apply hX (hGood true).2.2.1.compl,
          ← map_measureReal_apply hY (hGood false).2.2.1.compl,hLawX,hLawY]
      _ ≤ _ := by
        have hx : (gaussianFrom u s).real (good true)ᶜ ≤ N^(-D) := (hGood true).2.2.2.1
        have hy : (goe (n+1)).real (good false)ᶜ ≤ N^(-D) := (hGood false).2.2.2.1
        linarith only [hx,hy]
  · intro w hw
    have hs : 0 < s := (Real.rpow_pos_of_pos (by positivity) _).trans_le hsω₀
    have hx := hAmp i₀ (lo true) (hi true) (hGood true).1 (hGood true).2.1 time cutoff ht hCut
      R hR hRHi (ascendingGOEEigenvalue (X w)) (freeClassicalLocation u s)
      (ascendingGOEEigenvalue_mono _) (monotone_freeClassicalLocation_positive_time u hs)
      ((hGood true).2.2.2.2 (X w) hw.1)
    have hy := hAmp (⟨n/2,by omega⟩ : Fin (n+1)) (lo false) (hi false) (hGood false).1 (hGood false).2.1
      time cutoff ht hCut R hR hRHi (ascendingGOEEigenvalue (Y w)) lsyGOEClassicalLocation
      (ascendingGOEEigenvalue_mono _) (monotone_lsyGOEClassicalLocation (n+1))
      ((hGood false).2.2.2.2 (Y w) hw.2)
    change |∑ i : Fin (n+1), (F (ascendingGOEEigenvalue (X w) i)-F (freeClassicalLocation u s i))| ≤ N^β/2 at hx
    change |∑ i : Fin (n+1), (F (ascendingGOEEigenvalue (Y w) i)-F (lsyGOEClassicalLocation i))| ≤ N^β/2 at hy
    linarith only [hx,hy]

end LevyProbe
