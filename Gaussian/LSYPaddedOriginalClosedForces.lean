module

public import Gaussian.LSYPaddedOriginalAnchors
public import Gaussian.DysonPaddedObservedShortenedFlow
public import Gaussian.ShortRangeObservedSelectedForces
public import Gaussian.ShortRangeNativeOmissionRate
public import Gaussian.ShortRangeRoundedWideBand
public import Gaussian.LSYPaddedExactCenterSlope
public import Gaussian.ShortRangeObservedLabelVariation
public import Gaussian.LSYMatchedChartSampledDisplacement
public import Gaussian.LSYPaddedObservedCenterLocalLaw

/-! Original LSY omission, exterior force and relative rigidity on the actual padded carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped NNReal unitInterval BigOperators Interval

namespace LevyProbe

/-- The normalized padded carrier, its native chart provenance, and the selected
shortened flow and derivative on their common good event. -/
def LSYPaddedOriginalClosedForces
    (δ Areg sigma xi ε τ η D ω₀ ω₁ ωℓ ωA ωW qmask : ℝ) : Prop :=
    let Cghost := max (Areg+3) 5
    ∃ C Cgap Alog Blog c H r power grid margin Csmall Bpole Btrace : ℝ,
      0 < C ∧ 0 < Cgap ∧ Cgap ≤ C ∧ 0 ≤ Alog ∧ 0 ≤ Blog ∧ 0 < c ∧ 0 < H ∧ 0 < r ∧ 0 < power ∧ 0 ≤ grid ∧ 0 < margin ∧ 0 < Csmall ∧ 0 ≤ Bpole ∧ 0 ≤ Btrace ∧
      ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g : ℝ) (t₀ : ℝ≥0),
        0 < G → G ≤ ((n+1:ℕ):ℝ)^(-δ) → ((n+1:ℕ):ℝ)^(δ-1) ≤ g →
        RegularAt u 0 G g 10 Areg → ((n+1:ℕ):ℝ)^δ*g ≤ (t₀:ℝ) →
        (t₀:ℝ) ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        η*((n+1:ℕ):ℝ)^(ω₀-1) ≤ (t₀:ℝ) →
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
        ∀ (h : ℝ≥0), 0 < h → (h:ℝ) ≤ N^(-τ)*(t₀:ℝ) → κ*(h:ℝ) ≤ 10*M^(ω₁-1) →
          let U : ℝ≥0 := ⟨κ, (dysonPaddedEnergyScale_pos n).le⟩*h
          let QP := P.prod Q
          let T := Icc (0:ℝ) (U:ℝ)
          let aN := NNReal.coe_nonneg U
          let width := M*c*(r*(κ*G))/8
          ∃ k₀ : ℕ, ∃ il iu : Fin (2*n+1), ∃ good : Set Ω,
          ∃ lo hi : Fin (2*n+1), ∃ nativeX nativeY : ℝ → ℝ,
            let K := ⌊width⌋₊
            let ell := ⌊M^ωℓ⌋₊
            let cut := ⌊qmask*(k₀:ℝ)⌋₊
            let left := origin.val-cut
            let right := origin.val+cut
            let J := shortRangeIndexNeighbors (n:=2*n+1) left right ell
            let ext := Finset.univ.filter (fun i : Fin (2*n+1) => ⌊M^ωA⌋₊ < Nat.dist i.val origin.val)
            let X₀ := DysonPaddedPairWindow.normalizedStartPair
              (center:=center) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
            let start (w : Ω) (a : I) := dysonInterpolateInitial a.val (X₀ true w) (X₀ false w)
            let p := if Even (n+1) then (1:ℝ) else 1/2
            let μ (v : Ω × I) := interpolationReferenceMeasure p lo hi
              (affineSpectralPosition nativeY (fun x => nativeX x-nativeY x) v.2.val)
              (affineSpectralPosition (X₀ false v.1) (X₀ true v.1-X₀ false v.1) v.2.val)
            lo < hi ∧ LSYPaddedObservedChart u (t₀:ℝ) G center lo hi origin nativeX nativeY X₀ good
              margin (sigma/2) xi ωA Csmall ∧
            M^ωW ≤ (k₀:ℝ) ∧ K ≤ origin.val ∧ origin.val+K < 2*n+1 ∧ cut+ell ≤ K ∧
            (∀ i, i ∈ Icc il iu ↔ i.val ∈ Icc (origin.val-K) (origin.val+K)) ∧
            (∀ i : Fin (2*n+1), |(i:ℝ)-(origin:ℝ)| ≤ M^(ω₀/2) → i ∈ Icc il iu) ∧
            MeasurableSet good ∧ QP.real goodᶜ ≤ M^(-(D+2))+M^(-(D+2))+M^(-D) ∧
            ∃ (W : Fin (2*n+1) → DysonPaddedBrownianSamples n → C(ℝ≥0,ℝ))
              (Cnoise : Ω → DysonWindowPath (2*n+1) U) (Z X Γ : Ω × I → DysonWindowPath (2*n+1) U)
              (rates : Ω × I → Fin (2*n+1) → C(T,ℝ)),
              let rank (i : Fin (2*n+1)) (t : ℝ≥0) (w : Ω) := W i w.2 t
              let ℱ := dysonBrownianProductFiltration P Q (fun i t w => W i w t)
              let F (p : Ω × I) := shortRangeExteriorForcePath J ext M (Z p) (rates p origin)
              let minGap := (1/(M*Cgap))*(ell:ℝ)/2
              Measurable Cnoise ∧ Measurable Z ∧ Measurable X ∧ Measurable Γ ∧ Measurable rates ∧ Measurable F ∧
              Measurable (fun w : Ω => X₀ true w-X₀ false w) ∧
              (∀ a : I, Measurable[ℱ 0] (fun w => Γ (w,a)) ∧ Measurable[ℱ 0] (fun w => rates (w,a))) ∧
              (∀ i, Measurable (W i) ∧ IsFilteredPreBrownianReal ℱ (rank i) QP) ∧
              (∀ᵐ w ∂QP, ∀ t : T, ∀ i, Cnoise w t i = Real.sqrt (2*M⁻¹)*rank i t.val.toNNReal w) ∧
              (∀ s t : ℝ≥0, s ≤ t →
                let Δ (w : Ω) (i : Fin (2*n+1)) := rank i t w-rank i s w
                HasLaw Δ (Measure.pi fun _ : Fin (2*n+1) => gaussianReal 0 (t-s)) QP ∧
                Indep (ℱ s) (MeasurableSpace.comap Δ inferInstance) QP) ∧
              (∀ (a : I) (s : ℝ≥0) (hs : s ≤ U),
                Measurable[ℱ s] (fun w => restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (X (w,a))) ∧
                Measurable[ℱ s] (fun w => restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (F (w,a)))) ∧
              (∀ (w : Ω) (a : I) (t : T), Z (w,a) t = R.normalizedTraceTrack (fun _ => 0) w a.val t.val) ∧
              (∀ᵐ w ∂QP, Continuous (fun a : I => Z (w,a)) ∧ ∀ a : I,
                ((start w a,Cnoise w),Z (w,a)) ∈ dysonWindowSolutionGraph (2*n+1) aN) ∧
              (∀ a : I, ∀ᵐ w ∂QP,
                AdditiveDriftWindowSolves aN (shortRangeMaskedDysonRepulsion J M)
                  (start w a) (Cnoise w+dysonWindowSignalPrimitive aN (F (w,a))) (X (w,a)) ∧
                ∀ t, StrictMono (X (w,a) t)) ∧
              (∀ w ∈ good, ∀ a : I,
                LSYPaddedObservedCenter (μ (w,a)) aN (((origin:ℝ)+p)/M)
                  (dysonWindowCoordinate origin (Γ (w,a))) (rates (w,a) origin) ∧
                LSYPaddedObservedCenterLocalLaw (μ (w,a)) (dysonWindowCoordinate origin (Γ (w,a)))
                  (rates (w,a) origin) (Z (w,a)) (r*(κ*G)) (κ*G/4) (κ*(t₀:ℝ)) Bpole Btrace sigma ∧
                ∀ t : T, ∀ i : Fin (2*n+1), |(i:ℝ)-(origin:ℝ)| ≤ M^(ω₀/2) →
                    |Γ (w,a) t i-Γ (w,a) t origin-(((i:ℝ)-(origin:ℝ))/M)/semicircleDensity 0| ≤ grid/M) ∧
              (∃ d : Ω × I → ℝ → ℝ, ∀ᵐ w ∂(QP.restrict good),
                ‖X₀ true w-X₀ false w‖ ≤ 2*M^(Cghost+203) ∧
                (∀ a : I, ∀ t : T, 0 < t.val →
                  HasDerivWithinAt (fun b : ℝ => rates (w,projIcc 0 1 zero_le_one b) origin t)
                    (d (w,a) t.val) (Icc 0 1) a.val) ∧
                (∀ a : I, ContinuousOn (d (w,a)) (Ioc 0 (U:ℝ))) ∧
                ∀ a : I, ∀ t ∈ Ioc 0 (U:ℝ), |d (w,a) t| ≤ M^(Cghost+205)) ∧
              0 < minGap ∧ 1 ≤ ell ∧
              (∀ᵐ w ∂(QP.restrict good), ∀ (a : I) t i, ∀ j ∈ Finset.univ \ J i, i ≠ j →
                minGap ≤ |Z (w,a) t i-Z (w,a) t j|) ∧
              ∃ omission : ℝ, 0 ≤ omission ∧ (U:ℝ)*omission+M^xi/M ≤ M^ε/M ∧
                (U:ℝ)*omission ≤ M^(-1-power) ∧
                (∀ a : I,
                  (∀ᵐ w ∂QP, w ∈ good →
                    ‖X (w,a)-dysonWindowCenteredByRate aN (Z (w,a)) (rates (w,a) origin)‖ ≤ (U:ℝ)*omission) ∧
                  ∀ᵐ w ∂QP, w ∈ good → ∀ t : T,
                    Monotone (Γ (w,a) t) ∧ (∀ i, |F (w,a) t i| ≤ M+Blog*Real.log M) ∧
                    (∀ i ∈ Icc il iu, |X (w,a) t i-(Γ (w,a) t i-Γ (w,a) t origin)| ≤ M^ε/M ∧
                      |F (w,a) t i| ≤ Alog*Real.log M ∧ |rates (w,a) i t| ≤ Blog*Real.log M) ∧
                    (∀ i ∈ Icc il iu, ∀ j ∈ Icc il iu,
                      |Γ (w,a) t i-Γ (w,a) t j| ≤ (C/M)*(Nat.dist i.val j.val:ℝ) ∧
                      (Nat.dist i.val j.val:ℝ) ≤ (M*Cgap)*|Γ (w,a) t i-Γ (w,a) t j|) ∧
                    ∀ i j, HasDerivWithinAt
                      (fun s => Γ (w,a) (projIcc 0 (U:ℝ) aN s) j-Γ (w,a) (projIcc 0 (U:ℝ) aN s) i)
                      (rates (w,a) i t-rates (w,a) j t) T t.val) ∧
                ShortRangeObservedLabelVariation (QP.restrict good) aN J ext (X₀ true) (X₀ false)
                  Cnoise Z X (fun v => rates v origin) minGap
                  ⟨M^(Cghost+205),Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
                  ⟨M^(Cghost+207),Real.rpow_nonneg (Nat.cast_nonneg _) _⟩ (2*M^(-1-power))

set_option maxHeartbeats 800000 in
/-- The original native regular matrix and independent GOE starts give the
same jointly measured normalized shortened paths and canonical reference.
At the original mask the actual full path has uniform omitted-pair gaps.
The centered shortened path has the exact closed-window rigidity, logarithmic
force and measured-rate data needed by the directed finite-speed theorem. -/
theorem exists_eventually_lsy_padded_originalClosedForces
    {δ Areg sigma xi ε τ η q q' D ω₀ ωref ω₁ ωℓ ωA ωW qmask : ℝ}
    (hδ : 0 < δ) (hAreg : 1 < Areg) (hxi : 0 < xi) (hxiε : xi < ε) (hxiℓ : xi < ωℓ)
    (hxi₄ : xi < 1/4) (hsigma : 0 < sigma) (hsigmaxi : sigma < min (xi/2) (1/4))
    (hτ : 0 < τ) (hη : 0 < η) (hq : 0 < q) (hqq' : q < q') (hq' : q' < 1) (hD : 0 ≤ D)
    (hω₀ : 0 < ω₀) (hω₀₁ : ω₀ ≤ 1) (hωref : 0 ≤ ωref) (hRef : ωref < ω₀)
    (hω₁ : 0 < ω₁) (h₁ℓ : ω₁ ≤ ωℓ) (hℓ : ωℓ < 1)
    (hℓA : ωℓ ≤ ωA) (hAW : ωA < ωW) (hW₀ : ωW ≤ ω₀/2)
    (hTime : ω₁+ωA ≤ ωref) (hHeight : ω₁ ≤ (1+ωref)/4)
    (hSlack : ShortRangeNativeOmissionReserves ω₁ ωA ωℓ ωref xi)
    (hMask : 0 < qmask) (hMask₁ : qmask ≤ 1/4) :
    LSYPaddedOriginalClosedForces δ Areg sigma xi ε τ η D ω₀ ω₁ ωℓ ωA ωW qmask := by
  unfold LSYPaddedOriginalClosedForces
  intro Cghost
  have hωGap := h₁ℓ.trans (hℓA.trans (hAW.le.trans hW₀))
  have hCore : 2*max xi ωA < ω₀+1 := by
    have h := max_lt (show xi < (ω₀+1)/2 by linarith only [hxi₄,hω₀])
      (show ωA < (ω₀+1)/2 by linarith only [hAW,hW₀])
    linarith only [h]
  have hWpos : 0 < ωW := hω₁.trans_le (h₁ℓ.trans (hℓA.trans hAW.le))
  obtain ⟨l,L,B₁,B₂,V,P₀,Vlow,Wtrace,a,rCut,c,H,r,Cgrid,kHeight,
      hl,hL,hB₁,hB₂,hV,hP₀,hVlow,hWtrace,ha,hrCut,hc,hcL,hH,hr,hr₁,hr₈,hr₄,hAnchor⟩ :=
    exists_eventually_lsy_padded_originalAnchors_and_nativeChart hδ hAreg hxi hsigma hsigmaxi hτ hq hqq' hq' hD
      hη (show (0:ℝ) ≤ 20 by norm_num) hω₀ hω₀₁ hω₁.le hωGap
  let Cgap := max 1 H
  let C := max (8*Cgap) (max (V+1) (max H (1/c)))
  let Atrace := max (C+1) Wtrace
  let Blog := (P₀+1+7*V+5*(1:ℝ)*V)/Real.log 2
  let Alog := (4+4*(V+1))/Real.log 2+10*(V+1)+Blog
  have hCgap₁ : 1 ≤ Cgap := le_max_left _ _
  have hCgap : 0 < Cgap := zero_lt_one.trans_le hCgap₁
  have hC₈ : 8*Cgap ≤ C := le_max_left _ _
  have hC : 0 < C := (by positivity : 0 < 8*Cgap).trans_le hC₈
  have hVC : V+1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hHC : H ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCinv : 1/c ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAtrace : 0 ≤ Atrace := hWtrace.le.trans (le_max_right _ _)
  have hSmall : sigma ≤ xi := (hsigmaxi.trans_le (min_le_left _ _)).le.trans (half_le_self hxi.le)
  obtain ⟨hAlog,hBlog,hForces⟩ := eventually_exists_shortRange_observedSelectedForces
    (δ:=δ/4) (τ:=η/2) (κ:=r) (b:=3/4) (ωW:=ωW) (tracePower:=sigma) (q:=qmask)
    (by positivity) (half_pos hη) hωref hRef hxi.le hxiε hxiℓ hℓ hxi₄ hℓA hAW hCore hTime h₁ℓ hHeight
    hSmall hr hr₁ hc hH hV.le hP₀.le (by norm_num) hCgap₁ (le_max_right _ _) hC₈ hVC hHC hCinv
    (le_max_left _ _) hMask
  obtain ⟨power,hPower,hExactBound⟩ := exists_eventually_shortRange_native_exactOmission_power
    (κ:=r) (Cgap:=Cgap) (ω₁:=ω₁) (ωA:=ωA) (ωℓ:=ωℓ) (ωref:=ωref) (ξ:=xi)
    hc hP₀.le (b:=3/4) (by norm_num) hC.le hAtrace
  let Csmall := (2+2*B₁/(η/2))+B₁
  have hCsmall : 0 < Csmall := by dsimp [Csmall]; positivity
  let grid := max Cgrid 0
  have hGrid : 0 ≤ grid := le_max_right _ _
  have hσ₁ : sigma < 1/4 := hsigmaxi.trans_le (min_le_right _ _)
  have hSlope := eventually_lsy_padded_exactCenterSlope (β:=sigma/2) (a:=a) (r:=r) (l:=l) (L:=L)
    (B₁:=B₁) (B₂:=B₂) (c:=c) (D:=H) (b:=3/4) (U:=V) (B:=P₀) (H:=Cghost+203)
    hδ (div_nonneg hsigma.le (by norm_num)) ((half_lt_self hsigma).trans (hσ₁.trans (by norm_num)))
    ha hr hr₈ hl hc (by norm_num) hV.le hP₀.le (by dsimp [Cghost]; positivity)
  have hRad := eventually_lsy_mixed_fractional_radius (A:=1) (κ:=r) (τ:=η/2)
    (show 0 < δ/4 by positivity) (half_pos hη) hr zero_le_one
    (show 2*(sigma/2) < ω₀+1 by linarith only [hsigmaxi.trans_le (min_le_right _ _),hω₀])
  have hWide := eventually_lsy_classical_grid_lt_bulk_mass (ω₀:=ω₀) (half_pos hη) hc
    (show (0:ℝ)<1/8 by norm_num)
  have hMaskGuard := eventually_shortRange_native_maskGuards (hxi.trans hxiℓ) hℓA hAW hMask
  have hDim : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  have hGrow := (tendsto_natCast_atTop_atTop.comp hDim).eventually_ge_atTop (16*Cgap^2+3)
  have hTimeSmall : ∀ᶠ n : ℕ in atTop, P₀*((n+1:ℕ):ℝ)^(-τ) ≤ 1/2 := by
    have hNtop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
    have hLim := ((tendsto_rpow_neg_atTop hτ).comp hNtop).const_mul P₀
    rw [mul_zero] at hLim
    exact hLim.eventually_le_const (by norm_num)
  refine ⟨C,Cgap,Alog,Blog,c,H,r,power,grid,a,Csmall,P₀,Wtrace,hC,hCgap,
    (show Cgap ≤ C from (by linarith only [hCgap,hC₈])),hAlog,hBlog,hc,hH,hr,hPower hSlack,hGrid,ha,hCsmall,
    hP₀.le,hWtrace.le,?_⟩
  have hReferenceScale := (hDim.eventually hRad).and ((hDim.eventually hWide).and
    (eventually_dysonPadded_referenceClock_upper hδ))
  have hMaskScale := (hDim.eventually hMaskGuard).and
    (hDim.eventually (eventually_shortRangeConstant_le_nat_rpow 2 hWpos))
  refine (hAnchor.and ((hDim.eventually hForces).and (hReferenceScale.and
    (hMaskScale.and ((hDim.eventually hExactBound).and (hSlope.and (hGrow.and hTimeSmall))))))).mono ?_
  rintro n ⟨hAnchor,hForces,⟨hRad,hWide,hClockUp⟩,⟨hMaskGuard,hW₂⟩,hExactBound,hSlope,hEnvelope,hTimeSmall⟩
  intro u G g t₀ hG hGδ hg hRegular ht₀₁ ht₀₂ hDiag hBase ix iy hiy hOrigin hDensity
    center N M κ origin Seed Ω P outer gap Q _ R h hh hShort hNormalized U QP T aN width
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 1 ≤ n+1)
  have hM₁ : 1 ≤ M := by dsimp only [M]; exact_mod_cast (by omega : 1 ≤ 2*n+1)
  have hN := zero_lt_one.trans_le hN₁
  have hM := zero_lt_one.trans_le hM₁
  have hNM : N ≤ M := by dsimp only [N,M]; exact_mod_cast (by omega : n+1 ≤ 2*n+1)
  have hκ := dysonPaddedEnergyScale_pos n
  have hκ₁ := (dysonPaddedEnergyScale_bounds n).2
  have hκhalf := (dysonPaddedEnergyScale_bounds n).1
  have hG₁ : G ≤ 1 := hGδ.trans (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.2 hδ.le))
  have hκG : 0 < κ*G := mul_pos hκ hG
  have hGNorm₁ : κ*G ≤ 1 := (mul_le_of_le_one_left hG.le hκ₁).trans hG₁
  have hT₁ : (t₀:ℝ) ≤ 1 :=
    ht₀₂.trans ((mul_le_of_le_one_left (sq_nonneg G)
      (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.2 hδ.le))).trans
        (by simpa only [one_pow] using pow_le_pow_left₀ hG.le hG₁ 2))
  have hTnative : (h:ℝ) ≤ (t₀:ℝ) :=
    hShort.trans (mul_le_of_le_one_left t₀.coe_nonneg
      (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.2 hτ.le)))
  have hTcap : (U:ℝ) ≤ DysonPaddedPairWindow.normalizedHorizon n 1 := by
    rw [DysonPaddedPairWindow.normalizedHorizon_eq,NNReal.coe_one,mul_one]
    exact mul_le_of_le_one_right hκ.le (hTnative.trans hT₁)
  have hU₀ : 0 < U := NNReal.coe_pos.mp (mul_pos hκ (NNReal.coe_pos.mpr hh))
  have hPowNative : (h:ℝ) ≤ 20*N^(ω₁-1) := by
    have hSize := Real.rpow_le_rpow_of_nonpos hN hNM (by linarith only [hω₀₁,hωGap] : ω₁-1 ≤ 0)
    have hSmall := hNormalized.trans (mul_le_mul_of_nonneg_left hSize (by norm_num : (0:ℝ) ≤ 10))
    linarith only [hSmall,mul_le_mul_of_nonneg_right hκhalf h.coe_nonneg]
  have hClockLower : (η/2)*M^(ω₀-1) ≤ κ*(t₀:ℝ) :=
    (dysonPadded_clock_power_bounds n (show (0:ℝ) ≤ 20 by norm_num) hη.le hω₀₁ hω₁.le hBase hPowNative).1
  have hClockUpper : κ*(t₀:ℝ) ≤ M^(-(δ/4))*(κ*G)^2 := hClockUp G t₀ ht₀₂
  have hNormTime : (U:ℝ) ≤ 10*M^ω₁/M := by
    have he : M^(ω₁-1) = M^ω₁/M := by rw [Real.rpow_sub hM,Real.rpow_one]
    rw [mul_div_assoc,← he]
    exact hNormalized
  let ρ := r*(κ*G)
  have hρ : 0 < ρ := mul_pos hr hκG
  have hSource : 0 < κ*(t₀:ℝ) := (mul_pos (half_pos hη) (Real.rpow_pos_of_pos hM _)).trans_le hClockLower
  have hSmallPole : (U:ℝ)*(P₀/(κ*(t₀:ℝ))) ≤ 1/2 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hShort hκ.le) (div_nonneg hP₀.le hSource.le)) ?_
    have he : κ*(N^(-τ)*(t₀:ℝ))*(P₀/(κ*(t₀:ℝ))) = P₀*N^(-τ) := by
      field_simp [hSource.ne']
      exact div_self hSource.ne'
    rw [he]
    exact hTimeSmall
  obtain ⟨hTimeRadius,_⟩ := hRad (κ*G) (κ*(t₀:ℝ)) hκG hClockLower hClockUpper
  have hWidePow : M^(ω₀/2) ≤ width := by
    have hw := hWide ρ (κ*(t₀:ℝ)) hρ hClockLower hTimeRadius
    rw [Real.rpow_sub hM,Real.rpow_one] at hw
    exact ((div_lt_iff₀ hM).mp hw).le.trans_eq (by dsimp [width,ρ]; ring)
  have hW : M^ωW ≤ width := (Real.rpow_le_rpow_of_exponent_le hM₁ hW₀).trans hWidePow
  have hWide₂ : 2 ≤ width := (show 2 ≤ M^ωW from hW₂).trans hW
  obtain ⟨lo,hi,Xchart,Ychart,hCut,hMid,hXchart,hYchart,hEnds,hNativeChart,hSmooth,hAnchorData⟩ :=
    hAnchor u G g t₀ hG hGδ hg hRegular ht₀₁ ht₀₂ hDiag hBase ix iy hiy hOrigin hDensity
  let ψ (a : ℝ) := affineSpectralPosition Ychart (fun x => Xchart x-Ychart x) a
  have hRadiusBudget : ρ ≤ κ*G/4 := by
    obtain ⟨l,h,f,hRank,hChartX,_,hNativeX,_⟩ := hNativeChart
    have hRankOrder : l true < h true := (dysonPaddedRank (center true)).lt_iff_lt.mp (by
      rw [← (hRank true).1,← (hRank true).2]
      exact hCut)
    have hXmax : |Xchart hi| ≤ κ*G/16 := by
      rw [hChartX,(hRank true).2,dysonPaddedLabel_apply_embedded,abs_mul,abs_of_pos hκ]
      exact (mul_le_mul_of_nonneg_left (hNativeX _ ⟨hRankOrder.le,le_rfl⟩).2 hκ.le).trans_eq (by ring)
    have hEnd := (hEnds 1 ⟨zero_le_one,le_rfl⟩).2.1
    have hEndEq : ψ 1 hi = Xchart hi := by dsimp only [ψ,affineSpectralPosition,one_mul]; ring
    change a*(κ*G) ≤ ψ 1 hi at hEnd
    rw [hEndEq] at hEnd
    have hWidth := mul_le_mul_of_nonneg_right hr₈ hκG.le
    dsimp only [ρ]
    linarith only [hEnd.trans (le_abs_self _),hXmax,hWidth,hκG]
  obtain ⟨il,iu,hInner,hBand,pos,mRate,good,hPos,hRates,hMono,hGood,hTail,hFrame⟩ :=
    hAnchorData R h (NNReal.coe_pos.mpr hh) hShort hPowNative
  let zeroLabel : I := ⟨0,le_rfl,zero_le_one⟩
  have hEnergy : (L/M)*width ≤ a*(κ*G) := calc
    _ = (L*c)*(ρ/8) := by dsimp [width,ρ]; field_simp
    _ ≤ ρ/8 := mul_le_of_le_one_left (by positivity) hcL
    _ ≤ _ := by dsimp [ρ]; nlinarith only [mul_le_mul_of_nonneg_right hr₈ hκG.le,mul_pos ha hκG]
  obtain ⟨hWLeft,hWRight⟩ := shortRange_roundedWideBand_margins hMid hL
    ⟨(hEnds 0 zeroLabel.property).1,(hEnds 0 zeroLabel.property).2.1⟩ (mul_pos ha hκG)
    ((hSmooth.center 0 zeroLabel.property).1) ((hSmooth.chart 0 zeroLabel.property).2.1) hEnergy
  obtain ⟨k₀,lAux,rAux,hK,hFrac,hAuxL,hAuxR⟩ :=
    exists_shortRange_roundedWideBand origin (one_le_two.trans hWide₂) hMask.le hMask₁ hWLeft hWRight
  let K := ⌊width⌋₊
  let ell := ⌊M^ωℓ⌋₊
  let cut := ⌊qmask*(k₀:ℝ)⌋₊
  let left := origin.val-cut
  let right := origin.val+cut
  let J := shortRangeIndexNeighbors (n:=2*n+1) left right ell
  let ext := Finset.univ.filter (fun i : Fin (2*n+1) => ⌊M^ωA⌋₊ < Nat.dist i.val origin.val)
  have hK₀ : K ≤ origin.val := by exact_mod_cast (Nat.floor_le (zero_le_one.trans (one_le_two.trans hWide₂))).trans hWLeft
  have hKn : origin.val+K < 2*n+1 := by
    have hr : K ≤ 2*n+1-1-origin.val := by
      exact_mod_cast (Nat.floor_le (zero_le_one.trans (one_le_two.trans hWide₂))).trans hWRight
    omega
  obtain ⟨hk,_,hHalo⟩ := hMaskGuard k₀ width hW hK hFrac
  have hBand' (i : Fin (2*n+1)) :
      i ∈ Icc il iu ↔ i.val ∈ Icc (origin.val-K) (origin.val+K) := by
    obtain ⟨hL,hR,_,_⟩ := shortRange_wide_rankEndpoints lAux rAux origin il iu
      hAuxL hAuxR hWide₂ hK hBand
    change (il.val ≤ i.val ∧ i.val ≤ iu.val) ↔ i.val ∈ Icc (origin.val-K) (origin.val+K)
    rw [hL,hR]
    rfl
  let X₀ := DysonPaddedPairWindow.normalizedStartPair
    (center:=center) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
  have hPure (w : Ω) (hw : w ∈ good) (b : Bool) (i : Fin (2*n+1)) (hIn : i ∈ Icc lo hi) :
      |X₀ b w i-(if b then Xchart else Ychart) i| ≤ M^(sigma/2-1) := by
    have hStart (b : Bool) : X₀ b (w.1, 0) = X₀ b w := by
      rfl
    cases b
    · obtain ⟨_,_,_,hMatch,_⟩ := hFrame w hw (0:I)
      have h := hMatch i hIn
      change |affineSpectralPosition (X₀ false (w.1,0))
        (X₀ true (w.1,0)-X₀ false (w.1,0)) (0:ℝ) i-ψ 0 i| ≤ M^(sigma/2-1) at h
      simpa only [hStart,ψ,affineSpectralPosition,zero_mul,add_zero,Bool.false_eq_true,ite_false] using h
    · obtain ⟨_,_,_,hMatch,_⟩ := hFrame w hw (1:I)
      have h := hMatch i hIn
      change |affineSpectralPosition (X₀ false (w.1,0))
        (X₀ true (w.1,0)-X₀ false (w.1,0)) (1:ℝ) i-ψ 1 i| ≤ M^(sigma/2-1) at h
      simp only [hStart,ψ,affineSpectralPosition,one_mul,Pi.sub_apply] at h
      have he : X₀ false w i+(X₀ true w i-X₀ false w i)-
          (Ychart i+(Xchart i-Ychart i)) = X₀ true w i-Xchart i := by ring
      rw [he] at h
      exact h
  have hOrderedStart (w : Ω) (hw : w ∈ good) (b : Bool) : Monotone (X₀ b w) := by
    have hStart (b : Bool) : X₀ b (w.1, 0) = X₀ b w := rfl
    cases b
    · obtain ⟨_,_,hOrder,_⟩ := hFrame w hw (0:I)
      change Monotone (affineSpectralPosition (X₀ false (w.1,0))
        (X₀ true (w.1,0)-X₀ false (w.1,0)) (0:ℝ)) at hOrder
      have he : affineSpectralPosition (X₀ false (w.1,0))
          (X₀ true (w.1,0)-X₀ false (w.1,0)) (0:ℝ) = X₀ false w := by
        funext j
        simp only [affineSpectralPosition,zero_mul,add_zero,hStart]
      simpa only [he] using hOrder
    · obtain ⟨_,_,hOrder,_⟩ := hFrame w hw (1:I)
      change Monotone (affineSpectralPosition (X₀ false (w.1,0))
        (X₀ true (w.1,0)-X₀ false (w.1,0)) (1:ℝ)) at hOrder
      have he : affineSpectralPosition (X₀ false (w.1,0))
          (X₀ true (w.1,0)-X₀ false (w.1,0)) (1:ℝ) = X₀ true w := by
        funext j
        simp only [affineSpectralPosition,one_mul,Pi.sub_apply,hStart]
        ring
      simpa only [he] using hOrder
  have hCoreChart (w : Ω) (hw : w ∈ good) (i : Fin (2*n+1))
      (hNear : Nat.dist i.val origin.val ≤ ⌊M^ωA⌋₊) :
      |(i:ℝ)-(origin:ℝ)| ≤ M^ωA ∧
      (i:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) ∧ (origin:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) := by
    have hAbs : |(i:ℝ)-(origin:ℝ)| = (Nat.dist i.val origin.val:ℝ) := by
      by_cases hij : i.val ≤ origin.val
      · have hle : (i:ℝ) ≤ (origin:ℝ) := by exact_mod_cast hij
        rw [abs_of_nonpos (sub_nonpos.mpr hle),neg_sub,Nat.dist_eq_sub_of_le hij,Nat.cast_sub hij]
      · have hji : origin.val ≤ i.val := le_of_not_ge hij
        have hle : (origin:ℝ) ≤ (i:ℝ) := by exact_mod_cast hji
        rw [abs_of_nonneg (sub_nonneg.mpr hle),Nat.dist_eq_sub_of_le_right hji,Nat.cast_sub hji]
    have hNear' : |(i:ℝ)-(origin:ℝ)| ≤ M^ωA := by
      rw [hAbs]
      exact (show (Nat.dist i.val origin.val:ℝ) ≤ (⌊M^ωA⌋₊:ℝ) by exact_mod_cast hNear).trans
        (Nat.floor_le (Real.rpow_nonneg hM.le _))
    have hBandI : i ∈ Icc il iu := (hBand i).2
      (hNear'.trans ((Real.rpow_le_rpow_of_exponent_le hM₁ (hAW.le.trans hW₀)).trans hWidePow))
    have hBandO : origin ∈ Icc il iu := (hBand origin).2
      (by rw [sub_self,abs_zero]; exact (by norm_num : (0:ℝ) ≤ 2).trans hWide₂)
    obtain ⟨_,hInitialChart,_⟩ := hFrame w hw (0:I)
    exact ⟨hNear',(hInitialChart i hBandI).1,(hInitialChart origin hBandO).1⟩
  have hOriginal : LSYPaddedObservedChart u (t₀:ℝ) G center lo hi origin Xchart Ychart X₀ good
      a (sigma/2) xi ωA Csmall := by
    have hBsmall : B₁ ≤ Csmall := le_add_of_nonneg_left (by positivity : 0 ≤ (2:ℝ)+2*B₁/(η/2))
    refine ⟨hNativeChart,(fun α hα => ⟨(hEnds α hα).1,(hEnds α hα).2.1⟩),hOrderedStart,hPure,
      ⟨l,L,B₁,B₂,hl,hL,hB₁,hBsmall,hB₂,hSmooth⟩,(fun w hw i hNear => (hCoreChart w hw i hNear).2.1),?_⟩
    intro w hw i hNear
    obtain ⟨hNear',hHere,hCenter⟩ := hCoreChart w hw i hNear
    have hiChart : i ∈ Icc lo hi := ⟨by exact_mod_cast hHere.1.le,by exact_mod_cast hHere.2.le⟩
    have hψ₁ : ψ 1 i = Xchart i := by dsimp only [ψ,affineSpectralPosition,one_mul]; ring
    have hψ₀ : ψ 0 i = Ychart i := by simp only [ψ,affineSpectralPosition,zero_mul,add_zero]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB₁) (Real.rpow_nonneg hM.le _))
    apply abs_lsyMatchedChart_sampled_displacement_le hSmooth (half_pos hη) hB₁
      (by linarith only [hAW,hW₀] : 2*ωA ≤ ω₀) hClockLower hxi.le
      ((half_le_self hsigma.le).trans hSmall) hCenter hHere hNear'
    · rw [show affineSpectralPosition Ychart (fun x => Xchart x-Ychart x) 1 i = ψ 1 i from rfl,hψ₁]
      exact hPure w hw true i hiChart
    · rw [show affineSpectralPosition Ychart (fun x => Xchart x-Ychart x) 0 i = ψ 0 i from rfl,hψ₀]
      exact hPure w hw false i hiChart
  refine ⟨k₀,il,iu,good,lo,hi,Xchart,Ychart,hCut,hOriginal,(hW.trans hK),hK₀,hKn,hHalo,hBand',fun i hi => (hBand i).2 (hi.trans hWidePow),hGood,hTail,?_⟩
  have hd (b : Bool) : Measurable (dysonPaddedMatrixStarts (n:=n+1) b) := by
    cases b
    · exact (continuous_ascendingGOEEigenvalues _).measurable.comp measurable_snd
    · exact (continuous_ascendingGOEEigenvalues _).measurable.comp measurable_fst
  obtain ⟨hJsym,hJno,hJadj⟩ := shortRangeIndexNeighbors_admissible (n:=2*n) left right ell hk
  obtain ⟨W,X,hx₀,hy₀,hNoiseM,hZ,hF,hX,hΓ,hm,hBrown,hNoise,hFresh,hAtStart,hPrefix,hFull,hActual⟩ :=
    R.exists_normalizedObservedShortenedFlow hd (fun _ => 0) hU₀ hTcap J ext hJsym hJno hJadj origin hPos hRates
  let noise (w : Ω) := restrictDysonWindowPath hTcap (R.normalizedSignal w.2)
  let Z (u : Ω × I) := restrictDysonWindowPath hTcap (R.normalizedPath 0 u.2 u.1)
  let Γ (u : Ω × I) := dysonWindowPack (2*n+1) (U:ℝ) (pos (u.1.1,u.2))
  let rates (u : Ω × I) := mRate (u.1.1,u.2)
  simp only [mul_zero,add_zero] at hZ hF hPrefix hFull hActual
  have hTrack (w : Ω) (a : I) (t : T) : Z (w,a) t = R.normalizedTraceTrack (fun _ => 0) w a.val t.val := by
    have ht : t.val ∈ Icc (0:ℝ) (DysonPaddedPairWindow.normalizedHorizon n 1) :=
      ⟨t.property.1,t.property.2.trans hTcap⟩
    simp only [DysonPaddedPairWindow.normalizedTraceTrack,dite_eq_left a.property,mul_zero,add_zero,
      extendDysonWindowPath_of_mem _ _ ht]
    rfl
  let p := if Even (n+1) then (1:ℝ) else 1/2
  have hp : p ∈ Ioc (0:ℝ) 1 := by dsimp [p]; split <;> norm_num
  let start (w : Ω) (a : I) := dysonInterpolateInitial a.val (X₀ true w) (X₀ false w)
  let μ (u : Ω × I) := interpolationReferenceMeasure p lo hi (ψ u.2.val)
    (affineSpectralPosition (X₀ false u.1) (X₀ true u.1-X₀ false u.1) u.2.val)
  have hμ (u : Ω × I) : IsProbabilityMeasure (μ u) :=
    isProbabilityMeasure_interpolationReferenceMeasure hp.1.le hp.2 hCut
      ((hSmooth.jointContinuous.comp (continuous_const.prodMk continuous_id)).measurable) _
  have hOriginBand : origin ∈ Icc il iu :=
    (hBand origin).2 (by
      rw [sub_self,abs_zero]
      exact (by norm_num : (0:ℝ) ≤ 2).trans hWide₂)
  have hOriginProj : (projIcc il iu hInner origin).val = origin :=
    congrArg Subtype.val (projIcc_of_mem hInner hOriginBand)
  have hCenterData : ∀ w ∈ good, ∀ a : I,
      LSYPaddedObservedCenter (μ (w,a)) aN (((origin:ℝ)+p)/M)
        (dysonWindowCoordinate origin (Γ (w,a))) (rates (w,a) origin) ∧
      LSYPaddedObservedCenterLocalLaw (μ (w,a)) (dysonWindowCoordinate origin (Γ (w,a)))
        (rates (w,a) origin) (Z (w,a)) ρ (κ*G/4) (κ*(t₀:ℝ)) P₀ Wtrace sigma ∧
      ∀ t : T, ∀ i : Fin (2*n+1), |(i:ℝ)-(origin:ℝ)| ≤ M^(ω₀/2) →
          |Γ (w,a) t i-Γ (w,a) t origin-(((i:ℝ)-(origin:ℝ))/M)/semicircleDensity 0| ≤ grid/M := by
    intro w hw a
    obtain ⟨hBulk,_,_,_,_,hMass,hZero,_,hGrid,hPaths⟩ := hFrame w hw a
    let _ : IsProbabilityMeasure (μ (w,a)) := hμ (w,a)
    have hBulk' : CanonicalMixedBulkWindow (μ (w,a)) 0 ρ (U:ℝ) (κ*(t₀:ℝ)) c H
        (3/4) V P₀ (semicircleDensity 0) := hBulk
    change (μ (w,a)).real (Iic 0) = (((origin:ℝ)+p)/M) at hMass
    have hΓeq (t : T) (i : Fin (2*n+1)) (hi : i ∈ Icc il iu) :
        Γ (w,a) t i = classicalSpectralLocation
          (fun e => (freeSpectralMeasureLaw (μ (w,a)) t.val).real (Iic e)) (((i:ℝ)+p)/M) := by
      have hProj : (projIcc il iu hInner i).val = i :=
        congrArg Subtype.val (projIcc_of_mem hInner hi)
      have he := ((hPaths t).1 i).1
      rw [hProj] at he
      exact he
    refine ⟨⟨hμ (w,a),fun t => hΓeq t origin hOriginBand,
      (hΓeq ⟨0,le_rfl,aN⟩ origin hOriginBand).trans hZero,fun t => ((hPaths t).1 origin).2.2⟩,?_,?_⟩
    · have hLocation (t : T) : Γ (w,a) t origin ∈ Ioo (-ρ) ρ := by
        rw [hΓeq t origin hOriginBand,← hMass]
        simpa only [zero_sub,zero_add] using (hBulk'.classical.2 t.val t.property).1
      refine ⟨hRadiusBudget,hLocation,fun t ht => ((hPaths t).1 origin).2.1 ht,?_,?_⟩
      · intro t ht z₀ z₁ hZ₀ hZ₁ hIm₀ hIm₁
        exact hBulk'.norm_trace_sub_le hc hSource hP₀.le hSmallPole ⟨ht,t.property.2⟩
          (by simpa only [zero_sub,zero_add] using hZ₀) (by simpa only [zero_sub,zero_add] using hZ₁) hIm₀ hIm₁
      · intro t E hE v hv
        have hCorr : E ∈ Icc (q'*ψ a.val lo) (q'*ψ a.val hi) := by
          have hv := hr₄.trans (mul_le_mul_of_nonneg_right hqq'.le ha.le)
          have ho := mul_le_mul_of_nonneg_right hv hκG.le
          have hLo := mul_le_mul_of_nonneg_left (hEnds a.val a.property).1 (hq.trans hqq').le
          have hHi := mul_le_mul_of_nonneg_left (hEnds a.val a.property).2.1 (hq.trans hqq').le
          exact ⟨le_trans (by dsimp [ρ]; nlinarith only [ho,hLo,hκG,hr]) hE.1,
            hE.2.trans (by dsimp [ρ]; nlinarith only [ho,hHi,hκG,hr])⟩
        have hv' : v ∈ Icc (M^(sigma-1)) (M^kHeight) := ⟨hv.1,hv.2.trans (one_le_pow₀ hM₁)⟩
        change ‖stieltjesVector (Z (w,a) t) ((E:ℂ)+(v:ℂ)*Complex.I)-
          freeSpectralMeasureStieltjes (μ (w,a)) t.val ((E:ℂ)+(v:ℂ)*Complex.I)‖ ≤ Wtrace*M^sigma/(M*v)
        rw [hTrack]
        exact (hPaths t).2.2.1 E hCorr v hv'
    · intro t i hi
      have hᵢ := (hBand i).2 (hi.trans hWidePow)
      rw [hΓeq t i hᵢ,hΓeq t origin hOriginBand]
      exact (hGrid t i hi).trans (div_le_div_of_nonneg_right (le_max_left _ _) hM.le)
  let LabelData (w : Ω) (d : I → ℝ → ℝ) : Prop :=
    ‖X₀ true w-X₀ false w‖ ≤ 2*M^(Cghost+203) ∧
    (∀ a : I, ∀ t : T, 0 < t.val →
      HasDerivWithinAt (fun b : ℝ => rates (w,projIcc 0 1 zero_le_one b) origin t)
        (d a t.val) (Icc 0 1) a.val) ∧
    (∀ a : I, ContinuousOn (d a) (Ioc 0 (U:ℝ))) ∧
    ∀ a : I, ∀ t ∈ Ioc 0 (U:ℝ), |d a t| ≤ M^(Cghost+205)
  have hSlopes : ∀ᵐ w ∂(QP.restrict good), ∃ d, LabelData w d := by
    filter_upwards [ae_restrict_mem hGood,ae_mono Measure.restrict_le_self hFull] with w hw hFull
    let tZero : T := ⟨0,le_rfl,aN⟩
    have hInitial (a : I) : Z (w,a) tZero = start w a := by
      have he : extendDysonWindowPath aN (Z (w,a)) 0 = start w a := (hFull.2 a).1
      rw [extendDysonWindowPath_of_mem aN _ tZero.property] at he
      exact he
    have hSupport (a : I) (i : Fin (2*n+1)) :
        |start w a i| ≤ M^(Cghost+203) := by
      rw [← hInitial a,hTrack]
      obtain ⟨_,_,_,_,_,_,_,_,_,hPaths⟩ := hFrame w hw a
      exact (hPaths tZero).2.2.2.1 i
    have hx (i : Fin (2*n+1)) : |X₀ true w i| ≤ M^(Cghost+203) := by
      simpa [start,dysonInterpolateInitial] using hSupport (1:I) i
    have hy (i : Fin (2*n+1)) : |X₀ false w i| ≤ M^(Cghost+203) := by
      simpa [start,dysonInterpolateInitial] using hSupport (0:I) i
    have hRough : ‖X₀ true w-X₀ false w‖ ≤ 2*M^(Cghost+203) := by
      have hPow : 0 ≤ M^(Cghost+203) := Real.rpow_nonneg hM.le _
      have h1 : ‖X₀ true w‖ ≤ M^(Cghost+203) := (pi_norm_le_iff_of_nonneg hPow).2
        (fun i => by simpa only [Real.norm_eq_abs] using hx i)
      have h0 : ‖X₀ false w‖ ≤ M^(Cghost+203) := (pi_norm_le_iff_of_nonneg hPow).2
        (fun i => by simpa only [Real.norm_eq_abs] using hy i)
      exact ((norm_sub_le _ _).trans (add_le_add h1 h0)).trans_eq (by ring)
    obtain ⟨d,hJoint,hD,hBound⟩ := hSlope G g (t₀:ℝ) (h:ℝ) hG hG₁ hg ht₀₁ ht₀₂
      (NNReal.coe_pos.mpr hh) hTnative hp.1.le hp.2 hCut hXchart hYchart
      (X₀ true w) (X₀ false w) (semicircleDensity 0) hSmooth (by
        intro α hα
        let a : I := ⟨α,hα⟩
        obtain ⟨hBulk,_,hOrder,hMatch,_,hMass,_⟩ := hFrame w hw a
        exact ⟨(hEnds α hα).1,(hEnds α hα).2.1,hOrder,hMatch,(hEnds α hα).2.2,hBulk,hMass⟩)
      hx hy (fun a => rates (w,a) origin) (by
        intro a t ht
        obtain ⟨_,_,_,_,_,_,_,_,_,hPaths⟩ := hFrame w hw a
        obtain ⟨he,hr,_⟩ := (hPaths t).1 origin
        rw [hOriginProj] at he
        exact (hr ht).trans (congrArg (fun E : ℝ => (freeSpectralMeasureStieltjes (μ (w,a)) t.val (E:ℂ)).re) he))
    refine ⟨d,hRough,hD,?_,?_⟩
    · intro a
      exact continuousOn_iff_continuous_domRestrict.mpr
        (hJoint.comp (continuous_const.prodMk continuous_id))
    · intro a t ht
      have he : Cghost+203+2 = Cghost+205 := by ring
      simpa only [he,M] using hBound a t ht
  classical
  let selected (w : Ω) : I → ℝ → ℝ :=
    if hw : ∃ d, LabelData w d then Classical.choose hw else 0
  let d (u : Ω × I) := selected u.1 u.2
  have hD : ∀ᵐ w ∂(QP.restrict good), LabelData w (selected w) := by
    filter_upwards [hSlopes] with w hw
    unfold selected
    rw [dite_eq_left hw]
    exact Classical.choose_spec hw
  refine ⟨W,noise,Z,X,Γ,rates,hNoiseM,hZ,hX,hΓ,hm,hF,hx₀.sub hy₀,hAtStart,hBrown,hNoise,hFresh,hPrefix,hTrack,
    hFull,hActual,hCenterData,⟨d,hD⟩,?_⟩
  let traceL (a : I) := q'*ψ a.val lo
  let traceR (a : I) := q'*ψ a.val hi
  have hRegion (a₀ : I) : traceL a₀ ≤ -(2*ρ) ∧ 2*ρ ≤ traceR a₀ := by
    have hv : 4*r ≤ q'*a := hr₄.trans (mul_le_mul_of_nonneg_right hqq'.le ha.le)
    have ho := mul_le_mul_of_nonneg_right hv hκG.le
    have hLo := mul_le_mul_of_nonneg_left (hEnds a₀.val a₀.property).1 (hq.trans hqq').le
    have hHi := mul_le_mul_of_nonneg_left (hEnds a₀.val a₀.property).2.1 (hq.trans hqq').le
    exact ⟨by dsimp [traceL,ρ]; nlinarith only [ho,hρ,hLo],by dsimp [traceR,ρ]; nlinarith only [ho,hρ,hHi]⟩
  obtain ⟨omission,hOmission,hBudget,hExact,hMin,hk,hGap,hEst⟩ := hForces QP (κ*G) (κ*(t₀:ℝ))
    U hU₀ k₀ lAux rAux origin il iu hInner hκG hGNorm₁ p (semicircleDensity 0) (M^kHeight)
    hClockLower hClockUpper hNormTime hW hK hFrac hAuxL hAuxR hBand
    start noise Z X (fun u => pos (u.1.1,u.2)) rates μ hμ (fun a i => ψ a.val i) traceL traceR
    good hGood (hFull.mono fun _ hw => hw.2) hActual
    (one_le_pow₀ hM₁) hRegion (by
      intro w hw a
      obtain ⟨hBulk,hAnchors,_,_,_,_,hZero,_,_,hPaths⟩ := hFrame w hw a
      refine ⟨hBulk,fun i hi => (hAnchors i hi).2,hZero,fun t => hMono (w.1,a) t,?_,?_,?_⟩
      · intro t i hi
        rw [hTrack]
        have he : M^(xi-1) = M^xi/M := by rw [Real.rpow_sub hM,Real.rpow_one]
        exact ((hPaths t).2.1 i hi).trans_eq he
      · intro t E hE s hs
        rw [hTrack]
        have hs₀ : M^(sigma-1) ≤ s := by
          rw [Real.rpow_sub hM,Real.rpow_one]
          exact hs.1
        have hTrace := (hPaths t).2.2.1 E hE s ⟨hs₀,hs.2⟩
        have hDen : 0 ≤ M*s := mul_nonneg hM.le
          ((Real.rpow_nonneg hM.le _).trans hs₀)
        exact hTrace.trans (div_le_div_of_nonneg_right
          (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hM₁ hSmall)
            (Real.rpow_nonneg hM.le _) hAtrace) hDen)
      · intro t
        obtain ⟨hP,_,_,_,hRelative⟩ := hPaths t
        exact ⟨hP,fun i j => ⟨(hRelative i j).1,(hRelative i j).2.2⟩⟩)
  have hSharp := hExactBound (κ*G) (κ*t₀) U omission aN hNormTime hExact hSlack
  refine ⟨hMin,hk,hGap,omission,hOmission,hBudget,hSharp,?_,?_⟩
  · intro a
    obtain ⟨hDist,hE⟩ := hEst a
    refine ⟨hDist,?_⟩
    filter_upwards [hE] with w hw hwg t
    obtain ⟨hMono,hGlobal,hLocal,hSpace,hRate⟩ := hw hwg t
    have hB (i : Fin (2*n+1)) (hi : i ∈ Icc il iu) :
        i ∈ Finset.univ.filter (fun i : Fin (2*n+1) => i ∈ Icc il iu) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    exact ⟨hMono,hGlobal,fun i hi => hLocal i (hB i hi),
      fun i hi j hj => hSpace i (hB i hi) j (hB j hj),hRate⟩
  · let minGap := (1/(M*Cgap))*(ell:ℝ)/2
    let m (v : Ω × I) := rates v origin
    let Qgood := QP.restrict good
    have hm₀ : Measurable m := (measurable_pi_apply origin).comp hm
    have hRestrict : Qgood ≤ QP := Measure.restrict_le_self
    have hU₁ : (U:ℝ) ≤ 1 := hTcap.trans (by
      rw [DysonPaddedPairWindow.normalizedHorizon_eq,NNReal.coe_one,mul_one]
      exact hκ₁)
    have hSlopePower : Cghost+203+2 = Cghost+205 := by ring
    have hVarGood : ∀ᵐ w ∂Qgood,
        ‖X₀ true w-X₀ false w‖ ≤ 2*M^(Cghost+203) ∧
        Continuous (fun a : I => Z (w,a)) ∧
        (∀ a : I, ((dysonInterpolateInitial a.val (X₀ true w) (X₀ false w),noise w),Z (w,a)) ∈
          dysonWindowSolutionGraph (2*n+1) aN) ∧
        (∀ a : I, ∀ t : T, 0 < t.val →
          HasDerivWithinAt (fun b : ℝ => m (w,projIcc 0 1 zero_le_one b) t)
            (d (w,a) t.val) (Icc 0 1) a.val) ∧
        (∀ a : I, ContinuousOn (d (w,a)) (Ioc 0 (U:ℝ))) ∧
        (∀ a : I, ∀ t ∈ Ioc 0 (U:ℝ), |d (w,a) t| ≤ M^(Cghost+203+2)) ∧
        ∀ (a : I) t i, i ∈ ext → ∀ j ∈ Finset.univ \ J i, j ≠ i →
          minGap ≤ |Z (w,a) t i-Z (w,a) t j| := by
      filter_upwards [ae_mono hRestrict hFull,hD,hGap] with w hZ hDer hSeparation
      exact ⟨hDer.1,hZ.1,hZ.2,hDer.2.1,hDer.2.2.1,
        (by rw [hSlopePower]; exact hDer.2.2.2),
        fun a t i _ j hj hne => hSeparation a t i j hj hne.symm⟩
    have hClose (a : I) : ∀ᵐ w ∂Qgood,
        ‖X (w,a)-dysonWindowCenteredByRate aN (Z (w,a)) (m (w,a))‖ ≤ M^(-1-power) := by
      filter_upwards [ae_mono hRestrict (hEst a).1,ae_restrict_mem hGood] with w hw hwg
      exact (hw hwg).trans hSharp
    have hVariation := shortRangeObservedLabelVariation_of_actual_paths Qgood
      (NNReal.coe_pos.mpr hU₀) hU₁ J hJsym ext hCgap hk hEnvelope (Cghost+203) hx₀ hy₀
      hNoiseM hZ hm₀ hVarGood (fun a => ae_mono hRestrict (hActual a)) hClose
    have hExp : Cghost+203+4 = Cghost+207 := by ring
    simpa only [hExp,hSlopePower] using hVariation

end LevyProbe
