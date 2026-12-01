module

public import Gaussian.LSYPaddedSelectedRowTable
public import Gaussian.ShortRangeActualAlphaEndpoint
public import Gaussian.ShortRangeObservedLabelVariation

/-! The selected padded row table and the same-X label derivative give the centered comparison. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped NNReal BigOperators unitInterval Matrix

namespace LevyProbe

/-- The inputs of the actual padded row-to-label estimate on an arbitrary
carrier, supplied by the native or auxiliary prescribed comparison. -/
def LSYPaddedSelectedAlphaCoupling
    (ω₀ ω₁ qmask C Cgap Alog Blog Lgrid A Csmall omitGain D : ℝ) : Prop :=
  let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
  let ωℓ := ω₁+3*εa
  let ωA := (ωℓ+ω₀/2)/2
  let ωW := (ωA+ω₀/2)/2
  let η := min εa (ωA-ωℓ)/256
  let ξ := η/2
  let εcut := εa/2
  let εb := εa/4
  let failure := D+(A+3)+(1+1)+3
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (raw : ℝ≥0 → MeasurableSpace Ω) (hraw : Monotone raw),
    let dim := 2*n+1
    let M := (dim:ℝ)
    let origin := dysonPaddedMiddle n
    let ell := ⌊M^ωℓ⌋₊
    let core := shortRangeIndexBlock origin ⌊M^ωA⌋₊
    let near := shortRangeIndexBlock origin ⌊M^(ω₁+εcut)⌋₊
    let ext := Finset.univ.filter (fun i : Fin dim => ⌊M^ωA⌋₊ < Nat.dist i.val origin.val)
    let ρ := (semicircleDensity 0).toNNReal
    let cutoff := (M^ωℓ*(M*(ρ:ℝ))⁻¹).toNNReal
    ∀ (lo hi : Fin dim) (T : ℝ≥0) (k₀ width : ℕ),
    let hT := NNReal.coe_nonneg T
    let I₀ := Icc (0:ℝ) (T:ℝ)
    let ℱ := dysonAugmentedFiltration Q raw hraw
    let t₁ := M^(ω₁-1)
    let t₂ := M^(-(4*εa))*t₁
    let cut := ⌊qmask*(k₀:ℝ)⌋₊
    let left := origin.val-cut
    let right := origin.val+cut
    let J := shortRangeIndexNeighbors (n:=dim) left right ell
    let gap := (1/(M*Cgap))*(ell:ℝ)/2
    let Q₀ (i j : Fin dim) := M⁻¹*truncatedCauchyLabelDensity t₁.toNNReal ρ cutoff (((i.val:ℝ)-(j.val:ℝ))/M)
    (T:ℝ) ≤ 1 → 2*t₁ ≤ (T:ℝ) → (T:ℝ) ≤ 10*M^ω₁/M → 1 ≤ ell → M^ωW ≤ (k₀:ℝ) →
    width ≤ origin.val → origin.val+width < dim → cut+ell ≤ width →
    (∀ i : Fin dim, i.val ∈ Icc (origin.val-width) (origin.val+width) ↔ i ∈ Icc lo hi) →
    (∀ i : Fin dim, |(i.val:ℝ)-(origin.val:ℝ)| ≤ M^(ω₀/2) → i ∈ Icc lo hi) →
    ∀ (good : Set Ω) (startX startY : Ω → Fin dim → ℝ) (noise : Ω → DysonWindowPath dim T)
      (Z X Γ : Ω × I → DysonWindowPath dim T) (rates : Ω × I → Fin dim → C(I₀,ℝ))
      (rank : Fin dim → ℝ≥0 → Ω → ℝ),
    let d₀ (w : Ω) := startX w-startY w
    let initial (w : Ω) (a : I) := dysonInterpolateInitial a.val (startX w) (startY w)
    let F (v : Ω × I) := shortRangeExteriorForcePath J ext M (Z v) (rates v origin)
    let Y (v : Ω × I) := dysonWindowCenteredByRate hT (Z v) (rates v origin)
    MeasurableSet good → Q.real goodᶜ ≤ M^(-(failure+7)) → Measurable X → AEMeasurable d₀ Q →
    (∀ i, IsFilteredPreBrownianReal ℱ (rank i) Q) →
    (∀ s t : ℝ≥0, s ≤ t →
      let increment (w : Ω) (i : Fin dim) := rank i t w-rank i s w
      HasLaw increment (Measure.pi fun _ : Fin dim => gaussianReal 0 (t-s)) Q ∧
      Indep (ℱ s) (MeasurableSpace.comap increment inferInstance) Q) →
    (∀ᵐ w ∂Q, ∀ i, Continuous (fun t : ℝ≥0 => rank i t w)) →
    (∀ᵐ w ∂Q, ∀ t : I₀, ∀ i, noise w t i = Real.sqrt (2*M⁻¹)*rank i t.val.toNNReal w) →
    (∀ (α : I) (s : ℝ≥0) (hs : s ≤ T),
      Measurable[ℱ s] (fun w => restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (X (w,α))) ∧
      Measurable[ℱ s] (fun w => restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (F (w,α)))) →
    (∀ α : I, Measurable[ℱ 0] (fun w => Γ (w,α)) ∧ Measurable[ℱ 0] (fun w => rates (w,α))) →
    (∀ α : I, ∀ᵐ w ∂Q, AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J M) (initial w α)
      (noise w+dysonWindowSignalPrimitive hT (F (w,α))) (X (w,α)) ∧ ∀ t, StrictMono (X (w,α) t)) →
    (∀ α : I, ∀ᵐ w ∂Q, w ∈ good → ∀ t : I₀,
      Monotone (Γ (w,α) t) ∧ (∀ i : Fin dim, |F (w,α) t i| ≤ M+Blog*Real.log M) ∧
      (∀ i ∈ Icc lo hi, |X (w,α) t i-(Γ (w,α) t i-Γ (w,α) t origin)| ≤ M^η/M ∧
        |F (w,α) t i| ≤ Alog*Real.log M ∧ |rates (w,α) i t| ≤ Blog*Real.log M) ∧
      (∀ i ∈ Icc lo hi, ∀ j ∈ Icc lo hi,
        |Γ (w,α) t i-Γ (w,α) t j| ≤ (C/M)*(Nat.dist i.val j.val:ℝ) ∧
        (Nat.dist i.val j.val:ℝ) ≤ (M*Cgap)*|Γ (w,α) t i-Γ (w,α) t j|) ∧
      (∀ i : Fin dim, |(i.val:ℝ)-(origin.val:ℝ)| ≤ M^(ω₀/2) →
        |Γ (w,α) t i-Γ (w,α) t origin-(((i.val:ℝ)-(origin.val:ℝ))/M)/semicircleDensity 0| ≤ Lgrid/M) ∧
      ∀ i j : Fin dim, HasDerivWithinAt
        (fun s => Γ (w,α) (projIcc 0 (T:ℝ) hT s) j-Γ (w,α) (projIcc 0 (T:ℝ) hT s) i)
        (rates (w,α) i t-rates (w,α) j t) I₀ t.val) →
    (∀ᵐ w ∂Q.restrict good, (∀ j ∈ core, |d₀ w j| ≤ Csmall*M^ξ/M) ∧ ∀ j, |d₀ w j| ≤ 2*M^A) →
    ∀ (omission error : ℝ) (L : ℝ≥0),
    0 ≤ omission → (T:ℝ)*omission ≤ M^(-1-omitGain) →
    (∀ α : I, ∀ᵐ w ∂Q.restrict good, ‖X (w,α)-Y (w,α)‖ ≤ (T:ℝ)*omission) →
    ShortRangeObservedLabelVariation (Q.restrict good) hT J ext startX startY noise Z X
      (fun v => rates v origin) gap ⟨M^(A+1),Real.rpow_nonneg (Nat.cast_nonneg _) _⟩ L error →
    Q.real {w | ∃ t : I₀, t.val ∈ Icc (t₁-t₂) (t₁+t₂) ∧
      ∃ i : Fin dim, Nat.dist i.val origin.val ≤ ⌊M^(ω₁+εb)⌋₊ ∧
        M^(-1-c) < |Y (w,1) t i-Y (w,0) t i-(∑ j ∈ near, Q₀ i j*d₀ w j)|} ≤ M^(-D)

set_option maxHeartbeats 1400000 in
/-- Uniform true kernel rows and the exact continued label derivative give
one high-probability centered endpoint comparison on the given padded carrier. -/
theorem exists_eventually_lsy_paddedSelected_alphaCoupling
    {ω₀ ω₁ qmask C Cgap Alog Blog Lgrid A Csmall omitGain D : ℝ}
    (hω₀₁ : ω₀ ≤ 1) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/2)
    (hq : 0 < qmask) (hGap : 0 < Cgap) (hGapC : Cgap ≤ C) (hAlog : 0 ≤ Alog) (hBlog : 0 ≤ Blog)
    (hA : 0 ≤ A) (hSmall : 0 ≤ Csmall) (hOmit : 0 < omitGain) :
    LSYPaddedSelectedAlphaCoupling ω₀ ω₁ qmask C Cgap Alog Blog Lgrid A Csmall omitGain D := by
  unfold LSYPaddedSelectedAlphaCoupling
  intro εa ωℓ ωA ωW η ξ εcut εb failure
  let Dfar := A+4
  have hFar : 0 ≤ Dfar := by dsimp only [Dfar]; linarith only [hA]
  have hFarGap : A+3 < Dfar := by dsimp only [Dfar]; linarith
  obtain ⟨hεa,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hξcut,hEntryGap,_,_,_,_,_,_,_⟩ :=
    lsy_native_strict_endpoint_powers hω₀₁ hω₁ hSep
  obtain ⟨Centry,Cmid,row,hCentry,hCmid,hRow,hTable⟩ :=
    exists_eventually_lsy_paddedSelected_row_table (qstar:=qmask) (Lgrid:=Lgrid) (D:=failure) (Dfar:=Dfar)
      hω₀₁ hω₁ hSep hq hGap hGapC hAlog hBlog hFar
  obtain ⟨c,hc,hAlpha⟩ := exists_eventually_measure_shortRange_actualAlphaEndpoint
    (Crough:=2) (K:=1) (slackGain:=1) (D:=D) (ω₁:=ω₁)
    hA (by norm_num) hSmall (by norm_num) hGap hRow.le hCentry.le hCmid.le hξcut hEntryGap
    hFarGap hOmit (by norm_num)
  have hMtop : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro q
    filter_upwards [eventually_ge_atTop q] with n hn
    omega
  refine ⟨c,hc,?_⟩
  filter_upwards [hTable,hMtop.eventually hAlpha] with n hTable hAlpha
  intro Ω _ Q _ raw hraw dim M origin ell core near ext ρ cutoff lo hi T k₀ width hT I₀ ℱ t₁ t₂
    cut left right J gap Q₀ hT₁ hUTwo hUMax hell hW hWidthLeft hWidthRight hHalo hBand hNarrow
    good sx sy noise Z X Γ rates rank d₀ initial F Y hGood hTail hX hd₀ hBrown hFresh hCont hNoise
    hPrefix hAtStart hActual hMeasured hDisp omission error L hO hSharp hClose hVariation
  have hM₁ : 1 ≤ M := by dsimp only [M,dim]; exact_mod_cast (Nat.succ_pos (2*n))
  have hM := zero_lt_one.trans_le hM₁
  have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos hM _
  have h₂ : t₂ ≤ t₁ := mul_le_of_le_one_left ht₁.le
    (Real.rpow_le_one_of_one_le_of_nonpos hM₁ (by linarith only [hεa]))
  have hTail' : Q.real goodᶜ ≤ M^(-failure) := hTail.trans
    (Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith))
  obtain ⟨hSub,hDisj,hCount,hQ₀,_,_,_,sectionGood,_,_,hSec,hRows⟩ :=
    hTable Q raw hraw lo hi T k₀ width hUTwo hUMax hW hWidthLeft hWidthRight hHalo hBand hNarrow
      good noise initial (fun w a => Z (w,a)) X F Γ rates rank hGood hTail hX hBrown hFresh hCont hNoise
      hPrefix hAtStart (.of_forall fun w a => rfl) hActual hMeasured
  unfold ShortRangeObservedLabelVariation at hVariation
  obtain ⟨Gα,d,ξforce,safe,_,hd,hAgree,hVar⟩ := hVariation
  classical
  let E := Icc (t₁-t₂) (t₁+t₂)
  let ι := {i : Fin dim // Nat.dist i.val origin.val ≤ ⌊M^(ω₁+εb)⌋₊}
  have hEnd : t₁+t₂ ≤ (T:ℝ) := by linarith only [h₂,hUTwo]
  let times : C(E,I₀) := ⟨fun t => ⟨t.val,(sub_nonneg.mpr h₂).trans t.property.1,
    t.property.2.trans hEnd⟩,continuous_subtype_val.subtype_mk _⟩
  let ranks : ι → Fin dim := Subtype.val
  have hResult := hAlpha Q hT₁ left right ell hell ext times ranks near core hSub hDisj hCount
    Q₀ (fun i => hQ₀ (ranks i)) good hGood hTail' d₀ hd₀ X Gα Y d ξforce safe omission
    hd hO hSharp hAgree hClose hDisp (by
      filter_upwards [hVar] with w hw
      obtain ⟨_,hSafe,_,_,hL,hOrder,hInt,hSupp,hForce,hDer,hFTC,_,_,_,_⟩ := hw
      refine ⟨hSafe,?_,fun a ha => (hOrder a ha).2,fun a => (hInt a).2,hSupp,?_,hDer,fun t i => (hFTC t i).2⟩
      · refine hL.weaken (NNReal.coe_le_coe.mp ?_)
        simp only [one_mul,NNReal.toReal,d₀,gap,ell,M,dim]
        exact le_rfl
      · simpa only [one_mul,NNReal.toReal,d₀,gap,ell,M,dim] using hForce) sectionGood hSec (by
      intro a ha w hw
      obtain ⟨K,hK,hEst⟩ := hRows a w hw
      refine ⟨K,hK,?_,?_,?_⟩
      · exact fun t i => (hEst _ t.property (ranks i) i.property).1
      · exact fun t i => (hEst _ t.property (ranks i) i.property).2.1
      · exact fun t i => (hEst _ t.property (ranks i) i.property).2.2)
  refine (measureReal_mono ?_).trans hResult
  rintro w ⟨t,ht,i,hi,hBad⟩
  let u : E := ⟨t.val,ht⟩
  let j : ι := ⟨i,hi⟩
  let obs := shortRangeRankTimeProjection times ranks (Y (w,1)-Y (w,0))-
    shortRangeHomogeneousTarget near Q₀ ranks (d₀ w)
  have ha : times u = t := rfl
  have he : obs u j = Y (w,1) t i-Y (w,0) t i-(∑ k ∈ near, Q₀ i k*d₀ w k) := by
    simp only [obs,ContinuousMap.sub_apply,shortRangeRankTimeProjection_apply,ha,Pi.sub_apply]
    rfl
  have hBound := (norm_le_pi_norm (obs u) j).trans (ContinuousMap.norm_coe_le_norm obs u)
  rw [Real.norm_eq_abs,he] at hBound
  exact hBad.trans_le hBound

end LevyProbe
