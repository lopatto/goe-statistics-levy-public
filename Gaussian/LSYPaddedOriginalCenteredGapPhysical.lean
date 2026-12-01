module

public import Gaussian.LSYPaddedOriginalCenteredGap
public import Gaussian.LSYPaddedOriginalPhysicalCenters

/-! Both physical center errors and the centered coupling on a single carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal BigOperators unitInterval Matrix

namespace LevyProbe

/-- The same-start comparison keeps both native physical centers
and the original shifted microscopic gap on its common probability space. -/
def LSYPaddedOriginalCenteredGapAndPhysicalCenters (δ Areg τ η₀ D ω₀ ω₁ : ℝ) : Prop :=
  let Cghost := max (Areg+3) 5
  let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
  let ωℓ := ω₁+3*εa
  let ωA := (ωℓ+ω₀/2)/2
  let η := min εa (ωA-ωℓ)/256
  let ξ := η/2
  let sigma := ξ/8
  ∃ c cNative margin Csmall r Bpole Btrace : ℝ,
    0 < c ∧ 0 < cNative ∧ 0 < margin ∧ 0 < Csmall ∧ 0 < r ∧ 0 ≤ Bpole ∧ 0 ≤ Btrace ∧
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g : ℝ) (t₀ : ℝ≥0),
      0 < G → G ≤ ((n+1:ℕ):ℝ)^(-δ) → ((n+1:ℕ):ℝ)^(δ-1) ≤ g →
      RegularAt u 0 G g 10 Areg → ((n+1:ℕ):ℝ)^δ*g ≤ (t₀:ℝ) →
      (t₀:ℝ) ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      η₀*((n+1:ℕ):ℝ)^(ω₀-1) ≤ (t₀:ℝ) →
      ∀ (ix iy : Fin (n+1)), iy.val = n/2 → freeClassicalLocation u (t₀:ℝ) ix = 0 →
        freeDensity u t₀ 0 = semicircleDensity 0 →
      let center : Bool → Fin (n+1) := fun b => if b then ix else iy
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let origin := dysonPaddedMiddle n
      let Seed := UpperEntries (n+1) × UpperEntries (n+1)
      let Ω := Seed × DysonPaddedBrownianSamples n
      let P := (gaussianFrom u (t₀:ℝ)).prod (goe (n+1))
      let outer := 2*N^(Cghost+200)
      let gap := N^5
      ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q],
      ∀ R : DysonPaddedPairWindow P Q 1 center outer gap dysonPaddedMatrixStarts,
      ∀ (h : ℝ≥0), 0 < h → (h:ℝ) ≤ N^(-τ)*(t₀:ℝ) → κ*(h:ℝ) = 9*M^(ω₁-1) →
        let U : ℝ≥0 := ⟨κ, (dysonPaddedEnergyScale_pos n).le⟩*h
        let QP := P.prod Q
        let T := Icc (0:ℝ) (U:ℝ)
        let aN := NNReal.coe_nonneg U
        let t₁ := M^(ω₁-1)
        let t₂ := M^(-(4*εa))*t₁
        let near := shortRangeIndexBlock origin ⌊M^(ω₁+εa/2)⌋₊
        let X₀ := DysonPaddedPairWindow.normalizedStartPair
          (center:=center) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
        let p := if Even (n+1) then (1:ℝ) else 1/2
        let ρ := (semicircleDensity 0).toNNReal
        let cutoff := (M^ωℓ*(M*(ρ:ℝ))⁻¹).toNNReal
        let ζ (w : Ω) (i : Fin (2*n+1)) := ∑ j ∈ near,
          (M⁻¹*truncatedCauchyLabelDensity t₁.toNNReal ρ cutoff (((i.val:ℝ)-(j.val:ℝ))/M)) *
            (X₀ true w j-X₀ false w j)
        ∃ good : Set Ω, MeasurableSet good ∧ QP.real goodᶜ ≤ M^(-D) ∧
        ∃ lo hi : Fin (2*n+1), ∃ x y : ℝ → ℝ,
          lo < hi ∧ LSYPaddedObservedChart u (t₀:ℝ) G center lo hi origin x y X₀ good
            margin (sigma/2) ξ ωA Csmall ∧
          let μ (v : Ω × I) := interpolationReferenceMeasure p lo hi
            (affineSpectralPosition y (fun x₀ => x x₀-y x₀) v.2.val)
            (affineSpectralPosition (X₀ false v.1) (X₀ true v.1-X₀ false v.1) v.2.val)
          ∃ (Z : Ω × I → DysonWindowPath (2*n+1) U)
            (Γ rates : Ω × I → C(T,ℝ)),
            Measurable Z ∧ Measurable Γ ∧ Measurable rates ∧
            (∀ w a t, Z (w,a) t = R.normalizedTraceTrack (fun _ => 0) w a.val t.val) ∧
            (∀ w ∈ good, ∀ a : I, LSYPaddedObservedCenter (μ (w,a)) aN (((origin:ℝ)+p)/M)
              (Γ (w,a)) (rates (w,a))) ∧
            (∀ w ∈ good, ∀ a : I, LSYPaddedObservedCenterLocalLaw (μ (w,a)) (Γ (w,a)) (rates (w,a))
              (Z (w,a)) (r*(κ*G)) (κ*G/4) (κ*(t₀:ℝ)) Bpole Btrace sigma) ∧
            QP.real {w | w ∈ good ∧ ∃ t : T, t.val ∈ Icc (t₁-t₂) (t₁+t₂) ∧
              ∃ i : Fin (2*n+1), Nat.dist i.val origin.val ≤ ⌊M^(ω₁+εa/4)⌋₊ ∧
                M^(-1-c) < |(Z (w,1) t i-Γ (w,1) t)-(Z (w,0) t i-Γ (w,0) t)-ζ w i|} ≤ M^(-D) ∧
            QP.real {w | w ∈ good ∧ ∃ (b : Bool) (s : Icc (0:ℝ) (h:ℝ)),
              N^(-1-cNative) < |lsyPaddedCenterPhysical κ h aN (Γ (w,dysonPaddedEndpointLabel b)) s.val-
                (if b then freeClassicalLocation u ((t₀:ℝ)+s.val) ix else 0)|} ≤ N^(-D)

set_option maxHeartbeats 1000000 in
/-- The entire padded comparison, including the physical native endpoint
centers, is realized on the selected original joint carrier. -/
theorem exists_eventually_lsy_padded_originalCenteredGap_and_physicalCenters
    {δ Areg τ η₀ D ω₀ ω₁ : ℝ} (hδ : 0 < δ) (hAreg : 1 < Areg) (hτ : 0 < τ)
    (hη₀ : 0 < η₀) (hD : 0 ≤ D) (hω₀₁ : ω₀ ≤ 1) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/2) :
    LSYPaddedOriginalCenteredGapAndPhysicalCenters δ Areg τ η₀ D ω₀ ω₁ := by
  unfold LSYPaddedOriginalCenteredGapAndPhysicalCenters
  intro Cghost εa ωℓ ωA η ξ sigma
  have hFrame := exists_eventually_lsy_padded_originalCenteredGap_and_trace hδ hAreg hτ hη₀ hD hω₀₁ hω₁ hSep
  unfold LSYPaddedOriginalCenteredGapAndTrace at hFrame
  obtain ⟨c,margin,Csmall,r,Bpole,Btrace,hc,hMargin,hSmall,hr,hBpole,hBtrace,hFrame⟩ := hFrame
  obtain ⟨_,_,_,_,_,_,_,_,hξ,_,_,_,_,_,_,_,hNear,_,_,_,_,_,_,_,_⟩ :=
    lsy_native_strict_endpoint_powers hω₀₁ hω₁ hSep
  change 0 < ξ at hξ
  change ξ < εa/2 at hNear
  have hσ : 0 < sigma := by dsimp only [sigma]; positivity
  have hS : ω₁+sigma < ω₀/2 := by
    have hεa : εa ≤ (ω₀/2-ω₁)/64 := min_le_right _ _
    dsimp only [sigma]
    linarith only [hNear,hεa,hSep]
  have hω₁₁ : ω₁ < 1 := by linarith only [hω₀₁,hSep]
  obtain ⟨cNative,hcN,hNative⟩ := exists_eventually_lsy_padded_originalPhysicalCenters
    hδ hAreg hσ hτ hη₀ hD hω₁ hω₁₁ hS hr hBpole hBtrace
  refine ⟨c,cNative,margin,Csmall,r,Bpole,Btrace,hc,hcN,hMargin,hSmall,hr,hBpole,hBtrace,?_⟩
  filter_upwards [hFrame,hNative] with n hFrame hNative
  intro u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag hBase ix iy hiy hOrigin hDensity
    center N M κ origin Seed Ω P outer gap Q _ R h hh hShort hExact U QP T aN t₁ t₂ near X₀ p ρ cutoff ζ
  obtain ⟨good,hGood,hTail,lo,hi,x,y,hI,hChart,Z,Γ,rates,hZ,hΓ,hRates,hTrack,hCenter,hLocal,hErr⟩ :=
    hFrame u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag hBase ix iy hiy hOrigin hDensity R h hh hShort hExact
  refine ⟨good,hGood,hTail,lo,hi,x,y,hI,hChart,Z,Γ,rates,hZ,hΓ,hRates,hTrack,hCenter,hLocal,hErr,?_⟩
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast (Nat.succ_pos n)
  have hG₁ : G ≤ 1 := hGδ.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.2 hδ.le))
  let μ (v : Ω × I) := interpolationReferenceMeasure p lo hi
    (affineSpectralPosition y (fun x₀ => x x₀-y x₀) v.2.val)
    (affineSpectralPosition (X₀ false v.1) (X₀ true v.1-X₀ false v.1) v.2.val)
  exact hNative u G g t₀ hG hG₁ hg hReg ht₀₁ ht₀₂ hDiag hBase ix iy hOrigin R h hh hShort hExact.le
    (((origin:ℝ)+p)/M) μ good Z Γ rates hTrack hCenter hLocal

end LevyProbe
