module

public import Gaussian.LSYNativeGoodReferenceFields
public import Gaussian.LSYFixedOriginAnnularGrid
public import Gaussian.ShortRangeComparisonNativeGood
public import Gaussian.ShortRangeComparisonActualPathData
public import Gaussian.ShortRangeNativeForceCore
public import Gaussian.ShortRangeNativeWindowNumeric

/-! The original canonical grid estimates give the samplewise comparison frame. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- Use the measured canonical frame's actual error and spacing estimates
on the original sample. The initial and final parabolic analysis uses its
exact central grid, the broader observed reference, and the same force path
at all physical times. -/
theorem eventually_ae_shortRangeComparison_ready_of_native_grid
    {ω₀ ωA ωℓ ω₁ ε₂ η ρ floor cap gridConstant B : ℝ}
    (hA : ωA < ω₀/2) (hℓ : ωℓ < ω₀/2) (hη : 0 ≤ η)
    (hFloor : 0 < floor) (hρ : floor ≤ ρ) (hCap : 0 < cap)
    (hGrid : 0 ≤ gridConstant) (hB : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {T : ℝ≥0}
        (X F Z Γ : Ω → DysonWindowPath n T) (rate : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ))
        (left right origin : Fin n) (outerLeft outerRight : ℕ) (good : Set Ω),
        let N := (n:ℝ)
        let I := Icc (0:ℝ) (T:ℝ)
        let hT := NNReal.coe_nonneg T
        let ell := ⌊N^ωℓ⌋₊
        let core := ⌊N^ωA⌋₊
        let J := shortRangeIndexNeighbors (n:=n) left.val right.val ell
        let ext := Finset.univ.filter (fun i : Fin n => core < Nat.dist i.val origin.val)
        let position (t : ℝ) (w : Ω) := extendDysonWindowPath hT (X w) t
        let force (t : ℝ) (w : Ω) := extendDysonWindowPath hT (F w) t
        let reference (s : ℝ) (w : Ω) (i : Fin n) := Γ w (projIcc 0 (T:ℝ) hT s) i-Γ w (projIcc 0 (T:ℝ) hT s) origin
        let drift (t : ℝ) (w : Ω) := shortRangeAnchoredDrift J N (position t w) (force t w) 0
        let rigidFlat := max 1 (cap/floor)*(gridConstant+1)
        let L (w : Ω) := ShortRangeDirectedTailOn 0 T ell origin.val core ⌊N^(ωℓ+η)⌋₊ (N^(-(13:ℝ)))
          (shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val ell N⁻¹ (X w)))
        let S (w : Ω) (j : Fin 3) :=
          let v := shortRangeComparisonClockExponent ω₁ ε₂ j
          let cutoff := ⌊N^(v+η)⌋₊
          let speed := ⌊N^(v+2*η)⌋₊
          ShortRangeDirectedTailOn 0 T cutoff origin.val core speed (N^(-(2:ℝ)))
            (shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val cutoff N⁻¹ (X w)))
        (∀ i : Fin n, |(i.val:ℝ)-(origin.val:ℝ)| ≤ N^(ω₀/2) → i.val ∈ Icc outerLeft outerRight) →
        (∀ᵐ w ∂P, ∀ t : I, StrictMono (X w t)) →
        (∀ᵐ w ∂P, F w = shortRangeExteriorForcePath J ext N (Z w) (rate w)) →
        (∀ᵐ w ∂P, w ∈ good → ∀ t : I,
          (∀ i : Fin n, |F w t i| ≤ N+B*Real.log N) ∧
          (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight →
            |X w t i-(Γ w t i-Γ w t origin)| ≤ N^η/N) ∧
          (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
            |Γ w t i-Γ w t j| ≤ ((1/floor)/N)*(Nat.dist i.val j.val:ℝ) ∧
            (Nat.dist i.val j.val:ℝ) ≤ (N*cap)*|Γ w t i-Γ w t j|) ∧
          ∀ i : Fin n, |(i.val:ℝ)-(origin.val:ℝ)| ≤ N^(ω₀/2) →
            |Γ w t i-Γ w t origin-(((i.val:ℝ)-(origin.val:ℝ))/N)/ρ| ≤ gridConstant/N) →
        ∀ᵐ w ∂P, w ∈ good → L w → (∀ j, S w j) →
          ShortRangeComparisonNativeGood (X w) (fun t => drift t w) (fun t => force t w) (fun t => reference t w)
            left right origin outerLeft outerRight ω₁ ωℓ ωA ε₂ η ρ floor cap 1 rigidFlat := by
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_lsy_annularNatDist_le_flat_window hA hℓ,
    eventually_shortRange_native_forcePolynomial hB] with n hn hAnnular hPoly
  intro Ω _ P T X F Z Γ rate left right origin outerLeft outerRight good N I hT ell core J ext
    position force reference drift rigidFlat L S hBand hOrder hF hData
  have hN : 0 < N := Nat.cast_pos.mpr (zero_lt_one.trans_le hn)
  have hScale : N^η/N = 1*N^(η-1) := by rw [Real.rpow_sub hN,Real.rpow_one,one_mul]
  filter_upwards [hData,hOrder,hF] with w hData hOrder hForce hw hLarge hSmall
  have hDistinct : X w ∈ shortRangeDistinctParticlePaths n 0 T := fun t => (hOrder t).injective
  have hForceEq (t : I) : force t.val w = F w t := extendDysonWindowPath_of_mem _ (F w) t.property
  have hPositionEq (t : I) : position t.val w = X w t := extendDysonWindowPath_of_mem _ (X w) t.property
  obtain ⟨hWide,hFlat,hOuter,hSpace⟩ := lsy_nativeGood_reference_fields hT (X w) (Γ w) origin
    hη hFloor hρ hCap hGrid (rigidWide:=1) (W:=N^(ω₀/2)) (by norm_num)
    (fun i hi => ⟨hAnnular origin i hi,hBand i (hAnnular origin i hi)⟩)
    (fun t => (hData hw t).2.2.2)
    (fun t i hi => ((hData hw t).2.1 i hi).trans_eq hScale)
    (fun t => (hData hw t).2.2.1)
  refine ⟨hDistinct,hOrder,?_,hWide,hFlat,hOuter,hSpace,?_,?_,?_ ,hLarge,hSmall⟩
  · intro i
    exact (continuous_shortRangeAnchoredDrift J N (X w) hDistinct (fun t => force t w) (fun _ => 0)
      (continuous_extendDysonWindowPath hT (F w)) continuous_const i).continuousOn
  · intro t i
    unfold drift shortRangeAnchoredDrift shortRangeMaskedDysonRepulsion
    rw [hPositionEq t,sub_zero]
  · intro t i hi
    rw [hForceEq t,hForce]
    exact shortRangeExteriorForcePath_eq_zero_of_rank_core origin J N (Z w) (rate w) t hi
  · intro t i
    rw [hForceEq t]
    exact ((hData hw t).1 i).trans hPoly

end LevyProbe
