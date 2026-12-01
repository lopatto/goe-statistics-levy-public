module

public import Gaussian.LSYInitialPrimitiveShiftProbability
public import Gaussian.LSYPaddedNativePrimitiveClock
public import Gaussian.DysonPaddedPairWindow

/-! The original Appendix C carrier has the native cutoff shift bound on its exact clock.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal BigOperators Topology

namespace LevyProbe

/-- The deformed and GOE shifts on the actual initial product and future
Brownian carrier fit an arbitrary smaller rate power at the exact padded
clock. The probability estimate does not depend on the common driver. -/
theorem eventually_lsy_padded_native_cutoff_shift_bounds
    {δ A β ω₀ ω₁ ωℓ ε D : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hβ : 0 < β)
    (hω₀ : ω₀ ≤ min 1 (2*δ)) (hω₁ : 0 < ω₁) (hε : 0 ≤ ε)
    (hJump : ω₁ < ωℓ) (hRθ : ω₁+ε < ω₀/2) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g s : ℝ),
      0 < G → G ≤ ((n+1:ℕ):ℝ)^(-δ) → ((n+1:ℕ):ℝ)^(δ-1) ≤ g →
      RegularAt u 0 G g 10 A →
      ((n+1:ℕ):ℝ)^δ*g ≤ s → ((n+1:ℕ):ℝ)^(ω₀-1) ≤ s →
      s ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ i₀ : Fin (n+1), freeClassicalLocation u s i₀ = 0 →
      freeDensity u s 0 = semicircleDensity 0 →
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let ρ : ℝ≥0 := (semicircleDensity 0).toNNReal
      let t₁ := M^(ω₁-1)
      let time := (t₁/κ).toNNReal
      let cutoff := ((M^ωℓ*(M*(ρ:ℝ))⁻¹)/κ).toNNReal
      let R := t₁*M^ε/κ
      let F := cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time ρ cutoff)
      let P := (gaussianFrom u s).prod (goe (n+1))
      ∀ (Q : Measure (DysonPaddedBrownianSamples n)) [IsProbabilityMeasure Q],
        ∃ good, MeasurableSet good ∧ (P.prod Q).real goodᶜ ≤ 2*N^(-D) ∧
          ∀ w ∈ good,
            |∑ i : Fin (n+1), (F (ascendingGOEEigenvalue w.1.1 i)-F (freeClassicalLocation u s i))|+
            |∑ i : Fin (n+1), (F (ascendingGOEEigenvalue w.1.2 i)-F (lsyGOEClassicalLocation i))| ≤ N^β := by
  let ρ : ℝ≥0 := (semicircleDensity 0).toNNReal
  let ρ' : ℝ≥0 := ⟨semicircleDensity 0,semicircleDensity_nonneg_native 0⟩
  have hρ' : ρ' = ρ := by
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (semicircleDensity_nonneg_native 0)).symm
  have hρ : 0 < ρ := by
    rw [← hρ']
    change 0 < semicircleDensity 0
    rw [semicircleDensity_zero]
    positivity
  have hK : 0 ≤ (2:ℝ)^(ω₁+ε) := Real.rpow_nonneg (by norm_num) _
  have hω : ω₁ < ω₀/2 := (le_add_of_nonneg_right hε).trans_lt hRθ
  have hAmp := eventually_lsy_original_native_cutoff_shift_bounds.{0} hδ hA hβ hω₀ hω₁ hω hRθ hK hD
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_lsy_padded_native_primitive_clock hρ hω₁.le hJump hε,
    hAmp] with n hn hClock hAmp
  intro u G g s hG hG₁ hg hReg hsLo hsω₀ hsHi hDiag i₀ hi₀ hρMatch N M κ ρ₀ t₁ time cutoff R F P Q _
  have hN : 1 < N := by change (1:ℝ) < ((n+1:ℕ):ℝ); exact_mod_cast (by omega : 1 < n+1)
  have hG' : G < 1 := hG₁.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hN (neg_lt_zero.mpr hδ))
  let _ : IsProbabilityMeasure (gaussianFrom u s) := gaussianFrom_probability _ _
  let X (w : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n) := w.1.1
  let Y (w : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n) := w.1.2
  have hX : Measurable X := measurable_fst.comp measurable_fst
  have hY : Measurable Y := measurable_snd.comp measurable_fst
  have hLawX : (P.prod Q).map X = gaussianFrom u s := by
    change (P.prod Q).map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
    unfold P
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hLawY : (P.prod Q).map Y = goe (n+1) := by
    change (P.prod Q).map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
    unfold P
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  have h := hAmp u G g s hG hG' hg hReg hsLo hsω₀ hsHi hDiag i₀ hi₀ hρMatch
    time cutoff hClock.1 hClock.2.1 R hClock.2.2.1 hClock.2.2.2.1 (P.prod Q) X Y hX hY hLawX hLawY
  obtain ⟨good,hGood,hMass,hSmall⟩ := h
  refine ⟨good,hGood,hMass,?_⟩
  intro w hw
  let F' := cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time ρ' cutoff)
  have heq : F' = F := by
    change cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time ρ' cutoff) =
      cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time ρ cutoff)
    rw [hρ']
  have hPoint := hSmall w hw
  change |∑ i : Fin (n+1), (F' (ascendingGOEEigenvalue w.1.1 i)-F' (freeClassicalLocation u s i))|+
    |∑ i : Fin (n+1), (F' (ascendingGOEEigenvalue w.1.2 i)-F' (lsyGOEClassicalLocation i))| ≤ N^β at hPoint
  rwa [heq] at hPoint

end LevyProbe
