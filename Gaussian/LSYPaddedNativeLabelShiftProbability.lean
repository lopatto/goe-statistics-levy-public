module

public import Gaussian.LSYPaddedNativePrimitiveShiftProbability
public import Gaussian.LSYGOEInitialPrimitiveShiftProbability
public import Gaussian.LSYDeformedShiftCutoff

/-! The selected row's cutoff is expressed in label units and transported exactly to the physical primitive. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal BigOperators Topology

namespace LevyProbe

/-- The selected row and its native preimage use a label cutoff. The
corresponding physical radius is that cutoff divided by the density. -/
theorem eventually_lsy_padded_native_label_primitive_clock {ρ : ℝ≥0} (hρ : 0 < ρ)
    {ω₁ ωℓ ε : ℝ} (hω₁ : 0 ≤ ω₁) (hJump : ω₁ < ωℓ) (hε : 0 ≤ ε) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let κNN : ℝ≥0 := ⟨κ,(dysonPaddedEnergyScale_pos n).le⟩
      let t₁ := M^(ω₁-1)
      let jump := M^ωℓ*(M*(ρ:ℝ))⁻¹
      let time := (t₁/κ).toNNReal
      let cutoff := (jump/κ).toNNReal
      let rLab := t₁*M^ε/κ
      let R := rLab/(ρ:ℝ)
      N^(ω₁-1) ≤ (time:ℝ) ∧ time ≤ cutoff ∧
      0 < R ∧ R ≤ (2^(ω₁+ε)/(ρ:ℝ))*N^(ω₁+ε-1) ∧
      κNN*time = t₁.toNNReal ∧ κNN*cutoff = jump.toNNReal ∧ κ*R = t₁*M^ε/(ρ:ℝ) ∧
      goeShiftRawHeatProfileTest time ρ cutoff rLab =
        cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time ρ cutoff) := by
  filter_upwards [eventually_lsy_padded_native_primitive_clock hρ hω₁ hJump hε] with n h
  intro N M κ κNN t₁ jump time cutoff rLab R
  obtain ⟨hTime,hCut,hLab,hLabHi,hTimeEq,hCutEq,hREq⟩ := h
  have hρ' : 0 < (ρ:ℝ) := hρ
  refine ⟨hTime,hCut,div_pos hLab hρ',?_,hTimeEq,hCutEq,?_,?_⟩
  · exact (div_le_div_of_nonneg_right hLabHi hρ'.le).trans_eq (by ring)
  · change κ*(rLab/(ρ:ℝ)) = _
    rw [← mul_div_assoc,hREq]
  · have hR' : (ρ:ℝ)*R = rLab := mul_div_cancel₀ _ hρ'.ne'
    simpa only [hR'] using (goeShiftRawHeatProfileTest_eq_physical_cutoff (time:=time) (cutoff:=cutoff) hρ R)

/-- The native GOE marginal of either original comparison has the exact
selected label-profile statistic with an independently selectable small
power and arbitrary-power failure. -/
theorem eventually_lsy_goe_paddedClock_native_rawHeat_shift_bound
    {β ω₁ θ ωℓ ε D : ℝ} (hβ : 0 < β) (hω₁ : 0 < ω₁) (hθ₁ : θ ≤ 1/2)
    (hε : 0 ≤ ε) (hJump : ω₁ < ωℓ) (hRθ : ω₁+ε < θ) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let ρ : ℝ≥0 := (semicircleDensity 0).toNNReal
      let t₁ := M^(ω₁-1)
      let time := (t₁/κ).toNNReal
      let cutoff := ((M^ωℓ*(M*(ρ:ℝ))⁻¹)/κ).toNNReal
      let f := goeShiftRawHeatProfileTest time ρ cutoff (t₁*M^ε/κ)
      ∃ good : Set (UpperEntries (n+1)), MeasurableSet good ∧
        (goe (n+1)).real goodᶜ ≤ N^(-D) ∧ ∀ w ∈ good,
          |∑ i : Fin (n+1), (f (ascendingGOEEigenvalue w i)-f (lsyGOEClassicalLocation i))| ≤ N^β/2 := by
  let ρ : ℝ≥0 := (semicircleDensity 0).toNNReal
  have hρ' : (ρ:ℝ) = semicircleDensity 0 := Real.coe_toNNReal _ (semicircleDensity_nonneg_native 0)
  have hρ : 0 < ρ := by
    change 0 < (ρ:ℝ)
    rw [hρ',semicircleDensity_zero]
    positivity
  have hK : 0 ≤ (2:ℝ)^(ω₁+ε)/(ρ:ℝ) := by positivity
  have hω₁θ : ω₁ < θ := (le_add_of_nonneg_right hε).trans_lt hRθ
  filter_upwards [eventually_lsy_padded_native_label_primitive_clock hρ hω₁.le hJump hε,
    eventually_lsy_goe_native_cutoff_shift_bound (D:=D) hβ hω₁ hω₁θ hθ₁ hRθ hK] with n hClock hAmp
  intro N M κ ρ₀ t₁ time cutoff f
  let R := (t₁*M^ε/κ)/(ρ:ℝ)
  obtain ⟨ht,hCut,hR,hRHi,_,_,_,hEq⟩ := hClock
  have hFEq : f = cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time ρ cutoff) := hEq
  rw [hFEq]
  exact hAmp time cutoff ht hCut R hR hRHi

/-- On the actual native product and common Brownian carrier, the pair
of centered raw heat statistics uses the exact selected label cutoff. -/
theorem eventually_lsy_padded_native_rawHeat_shift_bounds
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
      let f := goeShiftRawHeatProfileTest time ρ cutoff (t₁*M^ε/κ)
      let P := (gaussianFrom u s).prod (goe (n+1))
      ∀ (Q : Measure (DysonPaddedBrownianSamples n)) [IsProbabilityMeasure Q],
        ∃ good, MeasurableSet good ∧ (P.prod Q).real goodᶜ ≤ 2*N^(-D) ∧
          ∀ w ∈ good,
            |∑ i : Fin (n+1), (f (ascendingGOEEigenvalue w.1.1 i)-f (freeClassicalLocation u s i))|+
            |∑ i : Fin (n+1), (f (ascendingGOEEigenvalue w.1.2 i)-f (lsyGOEClassicalLocation i))| ≤ N^β := by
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
  have hK : 0 ≤ (2:ℝ)^(ω₁+ε)/(ρ:ℝ) := by positivity
  have hω : ω₁ < ω₀/2 := (le_add_of_nonneg_right hε).trans_lt hRθ
  have hAmp := eventually_lsy_original_native_cutoff_shift_bounds.{0} hδ hA hβ hω₀ hω₁ hω hRθ hK hD
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_lsy_padded_native_label_primitive_clock hρ hω₁.le hJump hε,
    hAmp] with n hn hClock hAmp
  intro u G g s hG hG₁ hg hReg hsLo hsω₀ hsHi hDiag i₀ hi₀ hρMatch N M κ ρ₀ t₁ time cutoff f P Q _
  have hN : 1 < N := by change (1:ℝ) < ((n+1:ℕ):ℝ); exact_mod_cast (by omega : 1 < n+1)
  have hG' : G < 1 := hG₁.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hN (neg_lt_zero.mpr hδ))
  let _ : IsProbabilityMeasure (gaussianFrom u s) := gaussianFrom_probability _ _
  let seed : MeasurePreserving (Prod.fst : (UpperEntries (n+1) × UpperEntries (n+1)) ×
    DysonPaddedBrownianSamples n → _) (P.prod Q) P := measurePreserving_fst
  let X : MeasurePreserving (Prod.fst : UpperEntries (n+1) × UpperEntries (n+1) → _) P (gaussianFrom u s) :=
    measurePreserving_fst
  let Y : MeasurePreserving (Prod.snd : UpperEntries (n+1) × UpperEntries (n+1) → _) P (goe (n+1)) :=
    measurePreserving_snd
  let R := (t₁*M^ε/κ)/(ρ:ℝ)
  obtain ⟨ht,hCut,hR,hRHi,_,_,_,hEq⟩ := hClock
  obtain ⟨good,hGood,hMass,hSmall⟩ := hAmp u G g s hG hG' hg hReg hsLo hsω₀ hsHi hDiag i₀ hi₀ hρMatch
    time cutoff ht hCut R hR hRHi (P.prod Q) (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst)
    (X.comp seed).measurable (Y.comp seed).measurable (X.comp seed).map_eq (Y.comp seed).map_eq
  refine ⟨good,hGood,hMass,?_⟩
  intro w hw
  let F' := cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time ρ' cutoff)
  have heq : F' = f := by
    change cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time ρ' cutoff) = f
    rw [hρ']
    exact hEq.symm
  have hPoint := hSmall w hw
  change |∑ i : Fin (n+1), (F' (ascendingGOEEigenvalue w.1.1 i)-F' (freeClassicalLocation u s i))|+
    |∑ i : Fin (n+1), (F' (ascendingGOEEigenvalue w.1.2 i)-F' (lsyGOEClassicalLocation i))| ≤ N^β at hPoint
  rwa [heq] at hPoint

end LevyProbe
