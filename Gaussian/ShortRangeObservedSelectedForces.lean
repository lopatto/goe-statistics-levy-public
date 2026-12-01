module

public import Gaussian.ShortRangeNativeClosedWindowForces
public import Gaussian.ShortRangeNativeCompactFrame
public import Gaussian.ShortRangeNativeOriginalComparison
public import Gaussian.ShortRangeNativeOmittedGap

/-! Exact physical omission and force bounds for any measured ambient carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal unitInterval BigOperators

namespace LevyProbe

set_option maxHeartbeats 550000 in
/-- The actual full and shortened paths, together with the canonical measured
wide frame, give native relative rigidity and the original exterior force
bounds. The proof uses the literal original variable variance window and is
independent of how the common rank Brownian coordinates were obtained. -/
theorem eventually_exists_shortRange_observedSelectedForces
    {δ τ ω₀ ωref ξ ε ω₁ ωℓ ωA ωW tracePower κ c D V P₀ b Cgap C A q : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (href₀ : 0 ≤ ωref) (href : ωref < ω₀)
    (hξ : 0 ≤ ξ) (hξε : ξ < ε) (hξℓ : ξ < ωℓ) (hℓ : ωℓ < 1) (hξ₄ : ξ < 1/4)
    (hℓA : ωℓ ≤ ωA) (hAW : ωA < ωW) (hCore : 2*max ξ ωA < ω₀+1)
    (hTime : ω₁+ωA ≤ ωref) (h₁ℓ : ω₁ ≤ ωℓ) (hHeight : ω₁ ≤ (1+ωref)/4)
    (htracePowerξ : tracePower ≤ ξ) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc : 0 < c) (hD : 0 < D)
    (hV : 0 ≤ V) (hP₀ : 0 ≤ P₀) (hb : 0 < b)
    (hGap : 1 ≤ Cgap) (hGapD : D ≤ Cgap) (hC : 8*Cgap ≤ C)
    (hVC : V+1 ≤ C) (hDC : D ≤ C) (hCinv : 1/c ≤ C) (hA : C+1 ≤ A) (hq : 0 < q) :
    let Blog := (P₀+1+7*V+5*(1:ℝ)*V)/Real.log 2
    let Alog := (4+4*(V+1))/Real.log 2+10*(V+1)+Blog
    0 ≤ Alog ∧ 0 ≤ Blog ∧
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
      ∀ (G t₀ : ℝ) (T : ℝ≥0) (_hT : 0 < T)
      (k₀ : ℕ) (lo hi origin il iu : Fin n) (hInner : il ≤ iu)
      (_hG : 0 < G) (_hG₁ : G ≤ 1) (p ρ₀ high : ℝ),
      let N := (n:ℝ)
      let ρ := κ*G
      let width := N*c*ρ/8
      let cut := ⌊q*(k₀:ℝ)⌋₊
      let core := ⌊N^ωA⌋₊
      let k := ⌊N^ωℓ⌋₊
      let left := origin.val-cut
      let right := origin.val+cut
      let ext := Finset.univ.filter (fun i : Fin n => core < Nat.dist i.val origin.val)
      let band := Finset.univ.filter (fun i : Fin n => i ∈ Icc il iu)
      let J := shortRangeIndexNeighbors (n:=n) left right k
      let Ltime := Icc (0:ℝ) (T:ℝ)
      let hT₀ := NNReal.coe_nonneg T
      let St (e y : ℝ) := (e:ℂ)+(y:ℂ)*Complex.I
      τ*N^(ω₀-1) ≤ t₀ → t₀ ≤ N^(-δ)*G^2 → (T:ℝ) ≤ 10*N^ω₁/N →
      N^ωW ≤ width → width ≤ (k₀:ℝ) → q*(k₀:ℝ) ≤ width/2 →
      (lo.val:ℝ) = (origin.val:ℝ)-(k₀:ℝ) → (hi.val:ℝ) = (origin.val:ℝ)+(k₀:ℝ) →
      (∀ i : Fin n, i ∈ Icc il iu ↔ |(i.val:ℝ)-(origin.val:ℝ)| ≤ width) →
      ∀ (start : Ω → I → Fin n → ℝ) (noise : Ω → DysonWindowPath n T)
        (Z X : Ω × I → DysonWindowPath n T)
        (pos rates : Ω × I → Fin n → C(Ltime,ℝ)) (μ : Ω × I → Measure ℝ)
        (hμ : ∀ s, IsProbabilityMeasure (μ s)) (γ₀ : I → Fin n → ℝ)
        (traceLeft traceRight : I → ℝ) (good : Set Ω) (_hGood : MeasurableSet good),
        let Γ (w : Ω × I) := dysonWindowPack n (T:ℝ) (pos w)
        let F (w : Ω × I) := shortRangeExteriorForcePath J ext N (Z w) (rates w origin)
        (∀ᵐ w ∂P, ∀ a : I, ((start w a,noise w),Z (w,a)) ∈ dysonWindowSolutionGraph n hT₀) →
        (∀ a : I, ∀ᵐ w ∂P,
          AdditiveDriftWindowSolves hT₀ (shortRangeMaskedDysonRepulsion J N) (start w a)
            (noise w+dysonWindowSignalPrimitive hT₀ (F (w,a))) (X (w,a)) ∧
          ∀ t, StrictMono (X (w,a) t)) →
        1 ≤ high → (∀ a : I, traceLeft a ≤ -(2*ρ) ∧ 2*ρ ≤ traceRight a) →
        (∀ w ∈ good, ∀ a : I,
          let _ := hμ (w,a)
          let rank (i : Fin n) := ((i.val:ℝ)+p)/N
          let γ (t : ℝ) (i : Fin n) := classicalSpectralLocation
            (fun e => (freeSpectralMeasureLaw (μ (w,a)) t).real (Iic e)) (rank i)
          let f := pos (w,a)
          let m := rates (w,a)
          CanonicalMixedBulkWindow (μ (w,a)) 0 ρ T t₀ c D b V P₀ ρ₀ ∧
          (∀ i ∈ Icc il iu, CanonicalMixedInnerAnchorData (μ (w,a)) 0 ρ T (rank i) (γ₀ a i)) ∧
          γ 0 origin = 0 ∧
          (∀ t : Ltime, Monotone (fun i => f i t)) ∧
          (∀ t : Ltime, ∀ i ∈ Icc il iu, |Z (w,a) t i-f i t| ≤ N^ξ/N) ∧
          (∀ t : Ltime, ∀ e ∈ Icc (traceLeft a) (traceRight a), ∀ y ∈ Icc (N^tracePower/N) high,
            ‖stieltjesVector (Z (w,a) t) (St e y)-
              freeSpectralMeasureStieltjes (μ (w,a)) t.val (St e y)‖ ≤ A*N^ξ/(N*y)) ∧
          ∀ t : Ltime,
            (∀ i : Fin n, f i t = γ t.val (projIcc il iu hInner i).val ∧
              (0 < t.val → m i t = (freeSpectralMeasureStieltjes (μ (w,a)) t.val ((f i t):ℂ)).re) ∧
              HasDerivWithinAt (fun s => f i (projIcc 0 (T:ℝ) hT₀ s)) (-(m i t)) Ltime t.val) ∧
            ∀ i j : Fin n,
              HasDerivWithinAt
                (fun s => f j (projIcc 0 (T:ℝ) hT₀ s)-f i (projIcc 0 (T:ℝ) hT₀ s))
                (m i t-m j t) Ltime t.val ∧
              |m j t-m i t| ≤ (P₀/(b*t₀))*|f j t-f i t|) →
        ∃ omission : ℝ, 0 ≤ omission ∧ (T:ℝ)*omission+N^ξ/N ≤ N^ε/N ∧
          ShortRangeNativeOmissionBudget n κ c P₀ b Cgap C A G t₀ ωref ξ ωℓ ωA omission ∧
          let minGap := (1/(N*Cgap))*(k:ℝ)/2
          0 < minGap ∧ 1 ≤ k ∧
          (∀ᵐ w ∂(P.restrict good), ∀ (a : I) t i,
            ∀ j ∈ Finset.univ \ J i, i ≠ j → minGap ≤ |Z (w,a) t i-Z (w,a) t j|) ∧
          ∀ a : I,
            (∀ᵐ w ∂P, w ∈ good →
              ‖X (w,a)-dysonWindowCenteredByRate hT₀ (Z (w,a)) (rates (w,a) origin)‖ ≤ (T:ℝ)*omission) ∧
            ∀ᵐ w ∂P, w ∈ good → ∀ t : Ltime,
              Monotone (Γ (w,a) t) ∧ (∀ i : Fin n, |F (w,a) t i| ≤ N+Blog*Real.log N) ∧
              (∀ i ∈ band, |X (w,a) t i-(Γ (w,a) t i-Γ (w,a) t origin)| ≤ N^ε/N ∧
                |F (w,a) t i| ≤ Alog*Real.log N ∧ |rates (w,a) i t| ≤ Blog*Real.log N) ∧
              (∀ i ∈ band, ∀ j ∈ band,
                |Γ (w,a) t i-Γ (w,a) t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ) ∧
                (Nat.dist i.val j.val:ℝ) ≤ (N*Cgap)*|Γ (w,a) t i-Γ (w,a) t j|) ∧
              ∀ i j : Fin n, HasDerivWithinAt
                (fun s => Γ (w,a) (projIcc 0 (T:ℝ) hT₀ s) j-Γ (w,a) (projIcc 0 (T:ℝ) hT₀ s) i)
                (rates (w,a) i t-rates (w,a) j t) Ltime t.val := by
  intro Blog Alog
  obtain ⟨hAlog,hBlog,hBounds⟩ := eventually_shortRange_native_closedWindowForces_exactOmission hδ hτ href₀ href
    hξ hξε hξℓ hℓ hξ₄ hℓA hAW hCore hTime h₁ℓ hHeight htracePowerξ hκ hκ₁ hc hV hP₀ hb hGap hC hVC hDC hA hq
  refine ⟨hAlog,hBlog,?_⟩
  have hGap₀ : 0 < Cgap := zero_lt_one.trans_le hGap
  filter_upwards [hBounds,eventually_shortRange_nativeOmittedGap_geometry hξ hξℓ hℓA hAW hq hGap₀] with
    n hn hOmitted
  intro Ω _ P _ G t₀ T hT k₀ lo hi origin il iu hInner hG hG₁ p ρ₀ high
    N ρ width cut core k left right ext band J Ltime hT₀ St hTbase hTsource hTsmall hWpow hWcut hqCut hLo hHi
    hBand start noise Z X pos rates μ hμ γ₀ traceLeft traceRight good hGood Γ F hGraph hShort hHigh hTraceRegion hFrame
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt origin.isLt)
  obtain ⟨omission,hOmission,hBudget,hk,hExact,hAnalytic⟩ := hn G t₀ T hG hG₁ (NNReal.coe_pos.mpr hT)
    k₀ lo hi origin il iu hTbase hTsource hTsmall hWpow hWcut hqCut hLo hHi hBand
  obtain ⟨_,hLR,hLeft,hRight,hError⟩ := hOmitted k₀ width lo hi origin il iu hLo hHi
    hWpow hWcut hqCut hBand
  let minGap := (1/(N*Cgap))*(k:ℝ)/2
  have hK₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hMin : 0 < minGap := by dsimp [minGap]; positivity
  have hOrigin : origin ∈ Icc il iu := (hBand origin).mpr (by rw [sub_self,abs_zero]; positivity)
  have hBandEq (i : Fin n) : i ∈ band ↔ i ∈ Icc il iu := by
    simp only [band,Finset.mem_filter,Finset.mem_univ,true_and]
  have hOrder {w : Ω} {a : I} (h : ((start w a,noise w),Z (w,a)) ∈ dysonWindowSolutionGraph n hT₀)
      (t : Ltime) : StrictMono (Z (w,a) t) := by
    have h' := h.2.strictMono t.val t.property
    rw [extendDysonWindowPath_of_mem hT₀ (Z (w,a)) t.property] at h'
    exact h'
  refine ⟨omission,hOmission,hBudget,hExact,hMin,hk,?_,?_⟩
  · filter_upwards [ae_mono Measure.restrict_le_self hGraph,ae_restrict_mem hGood] with w hw hwg a t i j hj hij
    let _ : IsProbabilityMeasure (μ (w,a)) := hμ (w,a)
    obtain ⟨hBulk,hAnchors,hZero,_,hRigid,_,hPaths⟩ := hFrame w hwg a
    obtain ⟨_,_,hSpacing,_,_,_⟩ := shortRange_native_compactFrame hInner origin hOrigin (μ (w,a))
      hT₀ (mul_pos hκ hG) hc hD hCinv hGapD hBulk (pos (w,a)) (rates (w,a)) (γ₀ a) hAnchors hZero hPaths
    refine abs_particle_gap_ge_of_omitted_neighbors hij hLR hLeft hRight hj hk (Z (w,a) t) (Γ (w,a) t)
      (hOrder (hw a) t) (by positivity) hError (hRigid t) ?_
    intro k l hk hl
    have h := (hSpacing t k hk l hl).2
    rw [one_div,← div_eq_inv_mul]
    exact (div_le_iff₀ (mul_pos hN hGap₀)).mpr (h.trans_eq (mul_comm _ _))
  · intro a
    have hAnalyticAE : ∀ᵐ w ∂P, w ∈ good →
        Γ (w,a) ⟨0,le_rfl,hT₀⟩ origin = 0 ∧
        (∀ t : Ltime, HasDerivWithinAt (fun s => Γ (w,a) (projIcc 0 (T:ℝ) hT₀ s) origin)
          (-(rates (w,a) origin t)) Ltime t.val) ∧
        (∀ t : Ltime, ∀ i ∈ band, |Z (w,a) t i-Γ (w,a) t i| ≤ N^ξ/N) ∧
        (∀ t : Ltime, 0 < t.val → ∀ i : Fin n, i ∉ ext →
          |N⁻¹*∑ j ∈ Finset.univ \ J i, (Z (w,a) t i-Z (w,a) t j)⁻¹+rates (w,a) origin t| ≤ omission) ∧
        ∀ t : Ltime, Monotone (Γ (w,a) t) ∧
          (∀ i : Fin n, |F (w,a) t i| ≤ N+Blog*Real.log N) ∧
          (∀ i ∈ band, |F (w,a) t i| ≤ Alog*Real.log N ∧ |rates (w,a) i t| ≤ Blog*Real.log N) ∧
          (∀ i ∈ band, ∀ j ∈ band,
            |Γ (w,a) t i-Γ (w,a) t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ) ∧
            (Nat.dist i.val j.val:ℝ) ≤ (N*Cgap)*|Γ (w,a) t i-Γ (w,a) t j|) ∧
          ∀ i j : Fin n, HasDerivWithinAt
            (fun s => Γ (w,a) (projIcc 0 (T:ℝ) hT₀ s) j-Γ (w,a) (projIcc 0 (T:ℝ) hT₀ s) i)
            (rates (w,a) i t-rates (w,a) j t) Ltime t.val := by
      filter_upwards [hGraph] with w hw hwg
      let _ : IsProbabilityMeasure (μ (w,a)) := hμ (w,a)
      obtain ⟨hBulk,hAnchors,hZero,hMono,hRigid,hTrace,hPaths⟩ := hFrame w hwg a
      obtain ⟨hΓ0,hLocal,hSpacing,hRate,hVel,hRel⟩ := shortRange_native_compactFrame hInner origin hOrigin (μ (w,a))
        hT₀ (mul_pos hκ hG) hc hD hCinv hGapD hBulk (pos (w,a)) (rates (w,a)) (γ₀ a) hAnchors hZero hPaths
      have hBds := hAnalytic (Z (w,a)) (Γ (w,a)) (rates (w,a)) (μ (w,a))
        p ρ₀ (traceLeft a) (traceRight a) high hBulk (hOrder (hw a)) hMono (hTraceRegion a).1 (hTraceRegion a).2 hHigh
        (fun t i hi => ⟨(hLocal t i hi).1,(hLocal t i hi).2,hRigid t i hi⟩) hSpacing hRate hTrace
      refine ⟨hΓ0,fun t => hVel t origin,fun t i hi => hRigid t i ((hBandEq i).mp hi),hBds.1,?_⟩
      intro t
      obtain ⟨hGlobal,hWithin⟩ := hBds.2 t
      exact ⟨hMono t,hGlobal,fun i hi => hWithin i ((hBandEq i).mp hi),
        fun i hi j hj => hSpacing t i ((hBandEq i).mp hi) j ((hBandEq j).mp hj),hRel t⟩
    obtain ⟨hDistance,hShortRig⟩ := ae_shortRange_nativeOriginalComparison hT
      (fun w => start w a) noise (fun w => Z (w,a)) (fun w => X (w,a)) (fun w => F (w,a))
      (fun w => Γ (w,a)) (fun w => rates (w,a)) origin ext band good hOmission hBudget
      (hGraph.mono fun _ hw => ⟨hw a,rfl⟩) (hShort a)
      (hAnalyticAE.mono fun _ hw hGood => (hw hGood).2.2.2.1)
      (hAnalyticAE.mono fun _ hw hGood => ⟨(hw hGood).1,(hw hGood).2.1,(hw hGood).2.2.1⟩)
    refine ⟨hDistance,?_⟩
    filter_upwards [hAnalyticAE,hShortRig] with w hw hRig hwg t
    obtain ⟨hMono,hGlobal,hLocal,hSpace,hRel⟩ := (hw hwg).2.2.2.2 t
    exact ⟨hMono,hGlobal,fun i hi => ⟨hRig hwg t i hi,(hLocal i hi).1,(hLocal i hi).2⟩,hSpace,hRel⟩

end LevyProbe
