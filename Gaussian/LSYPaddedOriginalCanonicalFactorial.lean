module

public import Gaussian.LSYPaddedOriginalObservedFactorial
public import Gaussian.LSYPaddedOriginalCanonicalBand

/-! The original observed comparison in the exact common Fourier label band. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace LevyProbe

/-- The original deformed endpoint and its independent native GOE
reference, with the exact canonical band and physical scalar phases. -/
def LSYPaddedOriginalCanonicalFactorial {k : ℕ} (δ A τ D ω₀ ω₁ _S B : ℝ)
    (L : ℝ≥0) (F : (Fin (k+1) → ℝ) → ℝ) : Prop :=
  let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
  let ωℓ := ω₁+3*εa
  ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∀ q : ℝ, 0 < q → q ≤ min δ (ω₁/2) →
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g : ℝ) (s : ℝ≥0),
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let ρ := (semicircleDensity 0).toNNReal
      let Cghost := max (A+3) 5
      0 < G → G ≤ N^(-δ) → N^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      N^δ*g ≤ (s:ℝ) → (s:ℝ) ≤ N^(-δ)*G^2 → N^(ω₀-1) ≤ (s:ℝ) →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ ix : Fin (n+1), freeClassicalLocation u (s:ℝ) ix = 0 →
      freeDensity u s 0 = semicircleDensity 0 →
      let iy : Fin (n+1) := ⟨n/2,by omega⟩
      let center (b : Bool) := if b then ix else iy
      let P := (gaussianFrom u (s:ℝ)).prod (goe (n+1))
      let t₁ := M^(ω₁-1)
      let time := (t₁/κ).toNNReal
      let cutoff := ((M^ωℓ*(M*(ρ:ℝ))⁻¹)/κ).toNNReal
      let f := goeShiftRawHeatProfileTest time ρ cutoff (t₁*M^(εa/4)/κ)
      let ζx (w : UpperEntries (n+1)) := ∑ i : Fin (n+1),
        (f (ascendingGOEEigenvalue w i)-f (freeClassicalLocation u (s:ℝ) i))
      let ζy (w : UpperEntries (n+1)) := ∑ i : Fin (n+1),
        (f (ascendingGOEEigenvalue w i)-f (lsyGOEClassicalLocation i))
      ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q],
      ∀ R : DysonPaddedPairWindow P Q 1 center (2*N^(Cghost+200)) (N^5) dysonPaddedMatrixStarts,
      ∀ t : Icc (0:ℝ) ((1:ℝ≥0):ℝ), κ*t.val = t₁ →
        9*t.val ≤ N^(-τ)*(s:ℝ) → (s:ℝ)+t.val ≤ N^(-δ)*G^2 →
        let E := freeClassicalLocation u ((s:ℝ)+t.val) ix
        let m := ⌊N^q⌋₊
        ‖factorialTest (gaussianFrom u ((s:ℝ)+t.val)) E (ρ:ℝ) F-
          (∫ w, ∑ j ∈ goeCentralLabelTuples (n+1) k m,
            F (fun i => N*(ρ:ℝ)*R.nativePath false w t (j i)+ζx w.1.1-ζy w.1.2)
              ∂(P.prod Q))‖ ≤
          3^(k+1)*(L:ℝ)*C*N^(q*((k+1:ℕ):ℝ)-θ)+28*B*N^(((k+1:ℕ):ℝ)-D)

/-- Combining the actual observed factorial comparison with the exact native
label replacement costs only the stated probability term. -/
theorem exists_eventually_lsy_padded_originalCanonicalFactorial
    {δ A τ D ω₀ ω₁ S B : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hτ : 0 < τ)
    (hD : 0 ≤ D) (hω₀ : ω₀ ≤ min 1 (2*δ)) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/3)
    {k : ℕ} {L : ℝ≥0} {F : (Fin (k+1) → ℝ) → ℝ}
    (hLip : LipschitzWith L F) (hB : ∀ v, ‖F v‖ ≤ B)
    (hSupport : ∀ v i, S < |v i| → F v = 0) :
    LSYPaddedOriginalCanonicalFactorial δ A τ D ω₀ ω₁ S B L F := by
  have hObs := exists_eventually_lsy_padded_originalObservedFactorial hδ hA hτ hD hω₀ hω₁ hSep
    hLip hB hSupport
  unfold LSYPaddedOriginalObservedFactorial at hObs
  unfold LSYPaddedOriginalCanonicalFactorial
  intro εa ωℓ
  obtain ⟨θ,C,hθ,hC,hObs⟩ := hObs
  refine ⟨θ,C,hθ,hC,?_⟩
  intro q hq hqUp
  have hq₀ : q ≤ ω₀ := (hqUp.trans (min_le_right _ _)).trans (by linarith only [hω₁,hSep])
  have hCanon := eventually_norm_lsy_original_observed_integral_sub_canonical_band_le
    hδ hA hD hω₀ hω₁ hSep hq hq₀ hLip.continuous hB hSupport
  filter_upwards [hObs q hq hqUp,hCanon] with n hObs hCanon
  intro u G g s N M κ ρ Cghost hG hGδ hg hReg hsLo hsHi hsω₀ hDiag ix hIx hRho
    iy center P t₁ time cutoff f ζx ζy Q _ R t htExact htShort htHi E m
  obtain ⟨lo,hi,hLo,hHi,hObs⟩ := hObs u G g s hG hGδ hg hReg hsLo hsHi hsω₀ hDiag
    ix hIx hRho R t htExact htShort htHi
  have hBand := hCanon u G g s hG hGδ hg hReg hsLo hsHi hsω₀ hDiag ix hIx hRho R t htExact lo hi hLo hHi
  let X := factorialTest (gaussianFrom u ((s:ℝ)+t.val)) E (ρ:ℝ) F
  let v (w : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n)
      (i : Fin (n+1)) := N*(ρ:ℝ)*R.nativePath false w t i+ζx w.1.1-ζy w.1.2
  let Y := ∫ w, ∑ j ∈ orderedFactorialBand (k+1) (Finset.Icc lo hi), F (fun i => v w (j i)) ∂(P.prod Q)
  let Z := ∫ w, ∑ j ∈ goeCentralLabelTuples (n+1) k m, F (fun i => v w (j i)) ∂(P.prod Q)
  change ‖X-Z‖ ≤ _
  rw [show X-Z = (X-Y)+(Y-Z) by ring]
  exact (norm_add_le _ _).trans ((add_le_add hObs hBand).trans_eq (by ring))

end LevyProbe
