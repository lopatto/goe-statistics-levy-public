module

public import Gaussian.LSYPaddedOriginalClosedForces
public import Gaussian.LSYPaddedSelectedAlphaCoupling

/-! The normalized padded comparison on the selected original Brownian carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped NNReal BigOperators unitInterval Matrix

namespace LevyProbe

/-- The original padded Brownian comparison with the retained native chart and
all microscopic times and ranks of the centered coupling estimate. -/
def LSYPaddedOriginalCenteredGap (δ Areg τ η₀ D ω₀ ω₁ : ℝ) : Prop :=
  let Cghost := max (Areg+3) 5
  let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
  let ωℓ := ω₁+3*εa
  let ωA := (ωℓ+ω₀/2)/2
  let η := min εa (ωA-ωℓ)/256
  let ξ := η/2
  let sigma := ξ/8
  ∃ c margin Csmall : ℝ, 0 < c ∧ 0 < margin ∧ 0 < Csmall ∧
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
            QP.real {w | w ∈ good ∧ ∃ t : T, t.val ∈ Icc (t₁-t₂) (t₁+t₂) ∧
              ∃ i : Fin (2*n+1), Nat.dist i.val origin.val ≤ ⌊M^(ω₁+εa/4)⌋₊ ∧
                M^(-1-c) < |(Z (w,1) t i-Γ (w,1) t)-(Z (w,0) t i-Γ (w,0) t)-ζ w i|} ≤ M^(-D)

/-- The original padded Brownian comparison with the retained native chart and
all microscopic times and ranks of the centered coupling estimate. -/
def LSYPaddedOriginalCenteredGapAndTrace (δ Areg τ η₀ D ω₀ ω₁ : ℝ) : Prop :=
  let Cghost := max (Areg+3) 5
  let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
  let ωℓ := ω₁+3*εa
  let ωA := (ωℓ+ω₀/2)/2
  let η := min εa (ωA-ωℓ)/256
  let ξ := η/2
  let sigma := ξ/8
  ∃ c margin Csmall r Bpole Btrace : ℝ,
    0 < c ∧ 0 < margin ∧ 0 < Csmall ∧ 0 < r ∧ 0 ≤ Bpole ∧ 0 ≤ Btrace ∧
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
                M^(-1-c) < |(Z (w,1) t i-Γ (w,1) t)-(Z (w,0) t i-Γ (w,0) t)-ζ w i|} ≤ M^(-D)

set_option maxHeartbeats 1600000 in
/-- The original normalized starting data and actual padded Brownian driver
satisfy the centered homogeneous endpoint bound on their common carrier. -/
theorem exists_eventually_lsy_padded_originalCenteredGap_and_trace
    {δ Areg τ η₀ D ω₀ ω₁ : ℝ} (hδ : 0 < δ) (hAreg : 1 < Areg) (hτ : 0 < τ)
    (hη₀ : 0 < η₀) (hD : 0 ≤ D) (hω₀₁ : ω₀ ≤ 1) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/2) :
    LSYPaddedOriginalCenteredGapAndTrace δ Areg τ η₀ D ω₀ ω₁ := by
  unfold LSYPaddedOriginalCenteredGapAndTrace
  intro Cghost εa ωℓ ωA η ξ sigma
  let ωW := (ωA+ω₀/2)/2
  let ωref := ω₀-(ω₀/2-ω₁)/4
  let A := Cghost+204
  let failure := D+(A+3)+(1+1)+3
  let qmask : ℝ := 1/8
  obtain ⟨_,_,h₁ℓ,hℓA,hAW,hW₀,hA₁,hη,hξ,hξη,hξ₄,hξℓ,_,_,_,_,_,_,_,_,
    hωref,hRef,hTime,hCut,hHeight⟩ := lsy_native_strict_endpoint_powers hω₀₁ hω₁ hSep
  have hω₀ : 0 < ω₀ := by linarith only [hω₁,hSep]
  change 0 < ξ at hξ
  change ξ < 1/4 at hξ₄
  have hσ : 0 < sigma := by dsimp only [sigma]; positivity
  have hσξ : sigma < min (ξ/2) (1/4) := lt_min (by dsimp only [sigma]; linarith only [hξ])
    (by dsimp only [sigma]; linarith only [hξ₄])
  have hA : 0 ≤ A := by dsimp only [A,Cghost]; have h := le_max_right (Areg+3) (5:ℝ); linarith
  have hDF : 0 ≤ failure := by dsimp only [failure]; linarith only [hA,hD]
  have hDFsrc : 0 ≤ failure+8 := by linarith only [hDF]
  have hSlack : ShortRangeNativeOmissionReserves ω₁ ωA ωℓ ωref ξ := ⟨hTime,hCut,hHeight⟩
  have hℓ : ωℓ < 1 := hℓA.trans hA₁
  have hTime' : ω₁+ωA ≤ ωref := (le_add_of_nonneg_right hξ.le).trans hTime.le
  have hHeight' : ω₁ ≤ (1+ωref)/4 := (le_add_of_nonneg_right hξ.le).trans hHeight.le
  have hF := exists_eventually_lsy_padded_originalClosedForces
    (q:=1/4) (q':=1/2) (qmask:=qmask) hδ hAreg hξ hξη hξℓ hξ₄ hσ hσξ hτ hη₀
    (by norm_num) (by norm_num) (by norm_num) hDFsrc hω₀ hω₀₁ hωref.le hRef hω₁ h₁ℓ.le hℓ
    hℓA.le hAW hW₀.le hTime' hHeight' hSlack (by norm_num [qmask]) (by norm_num [qmask])
  unfold LSYPaddedOriginalClosedForces at hF
  obtain ⟨C,Cgap,Alog,Blog,c₀,H,r,power,Lgrid,margin,Csmall,Bpole,Btrace,hC,hCgap,hGapC,hAlog,hBlog,hc₀,hH,hr,hPower,
    hLgrid,hMargin,hSmall,hBpole,hBtrace,hForce⟩ := hF
  have hCpl := exists_eventually_lsy_paddedSelected_alphaCoupling
    (qmask:=qmask) (Lgrid:=Lgrid) (D:=D) hω₀₁ hω₁ hSep (by norm_num [qmask]) hCgap hGapC hAlog hBlog
    hA hSmall.le hPower
  unfold LSYPaddedSelectedAlphaCoupling at hCpl
  obtain ⟨c,hc,hCoupling⟩ := hCpl
  refine ⟨c,margin,Csmall,r,Bpole,Btrace,hc,hMargin,hSmall,hr,hBpole,hBtrace,?_⟩
  filter_upwards [hForce,hCoupling,eventually_ge_atTop (1:ℕ)] with n hForce hCoupling hn
  intro u G g t₀ hG hGδ hg hRegular ht₀₁ ht₀₂ hDiag hBase ix iy hiy hOrigin hDensity
    center N M κ origin Seed Ω P outer gap Q _ R h hh hShort hExact U QP T aN t₁ t₂ near X₀ p ρ cutoff ζ
  have hM₃ : 3 ≤ M := by dsimp only [M]; exact_mod_cast (by omega : 3 ≤ 2*n+1)
  have hM₁ : 1 ≤ M := (by norm_num : (1:ℝ) ≤ 3).trans hM₃
  have hM := zero_lt_one.trans_le hM₁
  have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos hM _
  have hUEq : (U:ℝ) = 9*t₁ := hExact
  have hUTwo : 2*t₁ ≤ (U:ℝ) := by rw [hUEq]; linarith only [ht₁]
  have hUMax : (U:ℝ) ≤ 10*M^ω₁/M := by
    have he : t₁ = M^ω₁/M := by dsimp only [t₁]; rw [Real.rpow_sub hM,Real.rpow_one]
    rw [mul_div_assoc,← he,hUEq]
    linarith only [ht₁]
  have hUZ : (U:ℝ) ≤ 1 := by
    have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 1 ≤ n+1)
    have hG₁ : G ≤ 1 := hGδ.trans (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by linarith only [hδ]))
    have hBase₁ : (t₀:ℝ) ≤ 1 := ht₀₂.trans
      ((mul_le_of_le_one_left (sq_nonneg G)
        (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hδ.le))).trans
        (pow_le_one₀ hG.le hG₁))
    have hh₁ : (h:ℝ) ≤ 1 := hShort.trans
      ((mul_le_of_le_one_left t₀.coe_nonneg
        (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hτ.le))).trans hBase₁)
    exact (mul_le_of_le_one_left h.coe_nonneg (dysonPaddedEnergyScale_bounds n).2).trans hh₁
  obtain ⟨k₀,il,iu,good,lo,hi,x,y,hI,hChart,hWide,hKLo,hKHi,hHalo,hBand,hNarrow,hGood,hTail,
    W,B,Z,X,Γ,rates,hB,hZ,hX,hΓ,hm,hFM,hd₀,hAtStart,hBrown,hNoise,hFresh,hPrefix,hTrack,_,hActual,hCenter,
    ⟨dCenter,hRough⟩,hMin,hk,hGap,omission,hOmission,hBudget,hSharp,hEst,hVariation⟩ :=
    hForce u G g t₀ hG hGδ hg hRegular ht₀₁ ht₀₂ hDiag hBase ix iy hiy hOrigin hDensity R h hh hShort
      (by rw [hExact]; linarith only [ht₁])
  let K := ⌊M*c₀*(r*(κ*G))/8⌋₊
  let ell := ⌊M^ωℓ⌋₊
  let cut := ⌊qmask*(k₀:ℝ)⌋₊
  let left := origin.val-cut
  let right := origin.val+cut
  let J := shortRangeIndexNeighbors (n:=2*n+1) left right ell
  let core := shortRangeIndexBlock origin ⌊M^ωA⌋₊
  let ext := Finset.univ.filter (fun i : Fin (2*n+1) => ⌊M^ωA⌋₊ < Nat.dist i.val origin.val)
  let F (p : Ω × I) := shortRangeExteriorForcePath J ext M (Z p) (rates p origin)
  let start (w : Ω) (a : I) := dysonInterpolateInitial a.val (X₀ true w) (X₀ false w)
  let rank (i : Fin (2*n+1)) (s : ℝ≥0) (w : Ω) := W i w.2 s
  let raw (s : ℝ≥0) := MeasurableSpace.comap
    (dysonBrownianProductPast (Ω:=Seed) (fun i s w => W i w s) s) inferInstance
  have hRaw : Monotone raw := monotone_dysonBrownianProductPast_comap _
  have hTail' : QP.real goodᶜ ≤ M^(-(failure+7)) := lsy_padded_row_common_tail_le hM₃ hTail
  have hTail'' : QP.real goodᶜ ≤ M^(-failure) := hTail'.trans
    (Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith))
  have hTailD : QP.real goodᶜ ≤ M^(-D) := hTail''.trans
    (Real.rpow_le_rpow_of_exponent_le hM₁ (by dsimp only [failure]; linarith only [hA]))
  have hRowData (a : I) := (hEst a).2
  have hData a : ∀ᵐ w ∂QP, w ∈ good → ∀ t : T,
      Monotone (Γ (w,a) t) ∧ (∀ i : Fin (2*n+1), |F (w,a) t i| ≤ M+Blog*Real.log M) ∧
      (∀ i ∈ Icc il iu, |X (w,a) t i-(Γ (w,a) t i-Γ (w,a) t origin)| ≤ M^η/M ∧
        |F (w,a) t i| ≤ Alog*Real.log M ∧ |rates (w,a) i t| ≤ Blog*Real.log M) ∧
      (∀ i ∈ Icc il iu, ∀ j ∈ Icc il iu,
        |Γ (w,a) t i-Γ (w,a) t j| ≤ (C/M)*(Nat.dist i.val j.val:ℝ) ∧
        (Nat.dist i.val j.val:ℝ) ≤ (M*Cgap)*|Γ (w,a) t i-Γ (w,a) t j|) ∧
      (∀ i : Fin (2*n+1), |(i:ℝ)-(origin:ℝ)| ≤ M^(ω₀/2) →
        |Γ (w,a) t i-Γ (w,a) t origin-(((i:ℝ)-(origin:ℝ))/M)/semicircleDensity 0| ≤ Lgrid/M) ∧
      ∀ i j, HasDerivWithinAt (fun s => Γ (w,a) (projIcc 0 (U:ℝ) aN s) j-Γ (w,a) (projIcc 0 (U:ℝ) aN s) i)
        (rates (w,a) i t-rates (w,a) j t) T t.val := by
    filter_upwards [hRowData a] with w hw hwg t
    obtain ⟨hMono,hGlobal,hLocal,hSpace,hDiff⟩ := hw hwg t
    exact ⟨hMono,hGlobal,hLocal,hSpace,(hCenter w hwg a).2.2 t,hDiff⟩
  let d₀ (w : Ω) := X₀ true w-X₀ false w
  let Y (v : Ω × I) := dysonWindowCenteredByRate aN (Z v) (rates v origin)
  have hClose (a : I) : ∀ᵐ w ∂QP.restrict good, ‖X (w,a)-Y (w,a)‖ ≤ (U:ℝ)*omission := by
    filter_upwards [ae_mono Measure.restrict_le_self (hEst a).1,ae_restrict_mem hGood] with w hw hwg
    exact hw hwg
  have hDisp : ∀ᵐ w ∂QP.restrict good,
      (∀ j ∈ core, |d₀ w j| ≤ Csmall*M^ξ/M) ∧ ∀ j, |d₀ w j| ≤ 2*M^A := by
    filter_upwards [hRough,ae_restrict_mem hGood] with w hw hwg
    refine ⟨?_,?_⟩
    · intro j hj
      have hj' : Nat.dist j.val origin.val ≤ ⌊M^ωA⌋₊ := by
        rw [Nat.dist_comm]
        exact (Finset.mem_filter.1 hj).2
      have h := hChart.local_displacement w hwg j hj'
      rw [Real.rpow_sub hM,Real.rpow_one] at h
      simpa only [d₀,Pi.sub_apply,mul_div_assoc] using h
    · intro j
      calc
        |d₀ w j| = ‖d₀ w j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖d₀ w‖ := norm_le_pi_norm (d₀ w) j
        _ ≤ 2*M^(Cghost+203) := hw.1
        _ ≤ 2*M^A := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hM₁ (by dsimp only [A]; linarith)) (by norm_num)
  let minGap := (1/(M*Cgap))*(ell:ℝ)/2
  let slope : ℝ≥0 := ⟨M^(A+1),Real.rpow_nonneg hM.le _⟩
  let cap : ℝ≥0 := ⟨M^(Cghost+207),Real.rpow_nonneg hM.le _⟩
  have hShape : slope = ⟨M^(Cghost+205),Real.rpow_nonneg hM.le _⟩ := by
    apply NNReal.eq
    have he : A+1 = Cghost+205 := by dsimp only [A]; ring
    change M^(A+1) = M^(Cghost+205)
    rw [he]
  have hVar : ShortRangeObservedLabelVariation (QP.restrict good) aN J ext (X₀ true) (X₀ false)
      B Z X (fun v => rates v origin) minGap slope cap (2*M^(-1-power)) := by
    rw [hShape]
    exact hVariation
  have hResult := hCoupling QP raw hRaw il iu U k₀ K hUZ hUTwo hUMax hk hWide hKLo hKHi hHalo
    (fun i => (hBand i).symm) hNarrow good (X₀ true) (X₀ false) B Z X Γ rates rank hGood hTail'
    hX hd₀.aemeasurable (fun i => (hBrown i).2) hFresh (.of_forall fun w i => (W i w.2).continuous)
    hNoise hPrefix hAtStart hActual hData hDisp omission (2*M^(-1-power)) cap hOmission hSharp hClose hVar
  refine ⟨good,hGood,hTailD,lo,hi,x,y,hI,hChart,Z,fun v => dysonWindowCoordinate origin (Γ v),
    fun v => rates v origin,hZ,?_,(measurable_pi_apply origin).comp hm,hTrack,
    fun w hw a => (hCenter w hw a).1,fun w hw a => (hCenter w hw a).2.1,?_⟩
  · exact (dysonWindowCoordinate origin).continuous.measurable.comp hΓ
  · refine le_trans (measureReal_mono ?_) hResult
    rintro w ⟨hw,t,ht,i,hi,hBad⟩
    have h1 := ((hCenter w hw (1:I)).1).centeredByRate_apply (Z (w,1)) t i
    have h0 := ((hCenter w hw (0:I)).1).centeredByRate_apply (Z (w,0)) t i
    refine ⟨t,ht,i,hi,?_⟩
    change M^(-1-c) < |Y (w,1) t i-Y (w,0) t i-ζ w i|
    change M^(-1-c) < |dysonWindowCenteredByRate aN (Z (w,1)) (rates (w,1) origin) t i-
      dysonWindowCenteredByRate aN (Z (w,0)) (rates (w,0) origin) t i-ζ w i|
    rw [h1,h0]
    exact hBad


/-- Exact same-carrier centered endpoint comparison in the form used by the
native endpoint and factorial observable transfer. -/
theorem exists_eventually_lsy_padded_originalCenteredGap
    {δ Areg τ η₀ D ω₀ ω₁ : ℝ} (hδ : 0 < δ) (hAreg : 1 < Areg) (hτ : 0 < τ)
    (hη₀ : 0 < η₀) (hD : 0 ≤ D) (hω₀₁ : ω₀ ≤ 1) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/2) :
    LSYPaddedOriginalCenteredGap δ Areg τ η₀ D ω₀ ω₁ := by
  have h := exists_eventually_lsy_padded_originalCenteredGap_and_trace hδ hAreg hτ hη₀ hD hω₀₁ hω₁ hSep
  unfold LSYPaddedOriginalCenteredGapAndTrace at h
  unfold LSYPaddedOriginalCenteredGap
  intro Cghost εa ωℓ ωA η ξ sigma
  obtain ⟨c,margin,Csmall,r,Bpole,Btrace,hc,hMargin,hSmall,_,_,_,hEv⟩ := h
  refine ⟨c,margin,Csmall,hc,hMargin,hSmall,?_⟩
  filter_upwards [hEv] with n hn
  intro u G g t₀ hG hGδ hg hRegular ht₀₁ ht₀₂ hDiag hBase ix iy hiy hOrigin hDensity
    center N M κ origin Seed Ω P outer gap Q _ R h hh hShort hExact U QP T aN t₁ t₂ near X₀ p ρ cutoff ζ
  obtain ⟨good,hGood,hTail,lo,hi,x,y,hI,hChart,Z,Γ,rates,hZ,hΓ,hRates,hTrack,hCenter,_,hErr⟩ :=
    hn u G g t₀ hG hGδ hg hRegular ht₀₁ ht₀₂ hDiag hBase ix iy hiy hOrigin hDensity R h hh hShort hExact
  exact ⟨good,hGood,hTail,lo,hi,x,y,hI,hChart,Z,Γ,rates,hZ,hΓ,hRates,hTrack,hCenter,hErr⟩

end LevyProbe
