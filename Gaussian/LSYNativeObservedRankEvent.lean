module

public import Gaussian.LSYNativeAlignedShiftSupport
public import Gaussian.LSYGOEAlignedShiftSupport
public import Gaussian.DysonPaddedNativeEndpointWindow
public import Gaussian.DysonPaddedPublishedProbability
public import Gaussian.DiagonalUpperOperatorNorm

/-! Both true native endpoint laws supply the same observed rank width on the original carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace LevyProbe

/-- The two original endpoint marginals give exact centered rank bands,
robust against every shift bounded by the smaller power. The LSY v4
native-to-padded position loss holds on this same original carrier. -/
theorem eventually_lsy_native_observed_rank_event
    {δ A q ξ β ω₀ ω₁ D S : ℝ} (hδ : 0 < δ) (hA : 1 < A)
    (hξ : 0 < ξ) (hξq : ξ < q) (hβq : β < q) (hqδ : q ≤ δ)
    (hq₀ : q ≤ ω₀/2) (hω₀ : ω₀ ≤ 1) (hω₁ : ω₁ < ω₀/3) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g s : ℝ),
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) → 0 ≤ s → s ≤ 1 →
      ∀ (ix : Fin (n+1)), let iy : Fin (n+1) := ⟨n/2,by omega⟩
      let center (b : Bool) := if b then ix else iy
      let N := ((n+1:ℕ):ℝ)
      let ρ := semicircleDensity 0
      let P := (gaussianFrom u s).prod (goe (n+1))
      ∀ (t : Icc (0:ℝ) ((1:ℝ≥0):ℝ)),
      t.val ≤ 2*N^(ω₁-1) → N^δ*g ≤ s+t.val → s+t.val ≤ N^(-δ)*G^2 →
      let E := freeClassicalLocation u (s+t.val) ix
      |E| ≤ G/8 →
      ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q],
      ∀ R : DysonPaddedPairWindow P Q 1 center (2*N^(max (A+3) 5+200)) (N^5) dysonPaddedMatrixStarts,
      let energy (b : Bool) := if b then E else 0
      let k := ⌊N^q⌋₊
      ∃ lo hi : Bool → Fin (n+1),
        (∀ b, (lo b:ℝ) = (center b:ℝ)-(k:ℝ) ∧ (hi b:ℝ) = (center b:ℝ)+(k:ℝ) ∧
          ((Finset.Icc (lo b) (hi b)).card:ℝ) ≤ 3*N^q) ∧
        (∀ b, (P.prod Q).real {w | ¬(N*ρ*(R.nativePath b w t (lo b)-energy b)+N^β < -S ∧
          S < N*ρ*(R.nativePath b w t (hi b)-energy b)-N^β)} ≤ N^(-D)) ∧
        (P.prod Q).real {w | ∃ b i, N^(-100:ℝ) <
          |R.paddedEndpoint b w t (dysonPaddedRank (center b) i)-R.nativePath b w t i|} ≤ N^(-D) := by
  let ρ := semicircleDensity 0
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hρLo : (1/A)/Real.pi ≤ ρ := by
    unfold ρ
    rw [semicircleDensity_zero]
    exact div_le_div_of_nonneg_right ((div_le_one hA₀).2 hA.le) Real.pi_pos.le
  have hρHi : ρ ≤ A/Real.pi := by
    unfold ρ
    rw [semicircleDensity_zero]
    exact div_le_div_of_nonneg_right hA.le Real.pi_pos.le
  have hNative := eventually_lsy_native_endpoint_aligned_shift_support.{0}
    (Q:=0) (S:=S) hδ hA hξ hξq hβq hqδ le_rfl hD
  have hGOE := eventually_lsy_goe_endpoint_aligned_shift_support.{0}
    (K:=2) (S:=S) hξ hξq hβq hq₀ hω₀ hω₁ (by norm_num) D
  have hPadding := eventually_measureReal_dysonPaddedPairWindow_original_bad_le A D
  filter_upwards [hNative,hGOE,hPadding] with n hNative hGOE hPadding
  intro u G g s hG hG₁ hg hReg hDiag hs₀ hs ix iy center N ρ₀ P t hClock hTimeLo hTimeHi E hE Q _ R energy k
  have hLaw := DysonPaddedPairWindow.hasLaw_native_matrixEndpoints u (⟨s,hs₀⟩:ℝ≥0) R t
  have hX : HasLaw (fun w => R.nativePath true w t)
      ((gaussianFrom u (s+t.val)).map ascendingGOEEigenvalue) (P.prod Q) := hLaw.1
  have hY : HasLaw (fun w => R.nativePath false w t)
      ((gaussianMixture (goe (n+1)) t.val).map ascendingGOEEigenvalue) (P.prod Q) := by
    rw [gaussianMixture_goe_ascending_eq_scaled (n+1) t.property.1]
    exact hLaw.2
  have hZero : |freeClassicalLocation u (s+t.val) ix-E| ≤ 0/N := by unfold E; rw [sub_self,abs_zero,zero_div]
  obtain ⟨lx,hx,hlx,hhx,hXCard,hXMass⟩ :=
    hNative u G g (s+t.val) hG hG₁ hg hReg hTimeLo hTimeHi hDiag ix hE E ρ hρLo hρHi hZero
  obtain ⟨ly,hy,hly,hhy,hYCard,hYMass⟩ := hGOE t.val t.property.1 hClock
  let lo (b : Bool) := if b then lx else ly
  let hi (b : Bool) := if b then hx else hy
  refine ⟨lo,hi,?_,?_,?_⟩
  · intro b; cases b
    · exact ⟨hly,hhy,hYCard⟩
    · exact ⟨hlx,hhx,hXCard⟩
  · intro b
    cases b
    · simpa only [energy, Bool.false_eq_true, ↓reduceIte,sub_zero,lo,hi] using
        hYMass (P:=P.prod Q) (x:=fun w => R.nativePath false w t) hY
    · exact hXMass (P:=P.prod Q) (x:=fun w => R.nativePath true w t) hX
  · have hNorm : ‖u‖ ≤ N^A := by
      rw [norm_upperEntries_eq_euclidean_of_diagonal u hDiag]
      exact hReg.2.1
    refine (measureReal_mono ?_).trans (hPadding u s hs center R hNorm)
    rintro w ⟨b,i,h⟩
    exact ⟨b,t,i,h⟩

end LevyProbe
