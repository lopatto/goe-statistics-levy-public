module

public import Gaussian.ShortRangeNativeMaskGuards
public import Gaussian.ShortRangeNativeClassicalGeometry
public import Gaussian.ShortRangeIndexMaskBridges
public import Gaussian.DysonGOEWindowPrefix
public import Gaussian.DysonRankStartEntries

/-! Actual uniform gaps for every interaction omitted by the native source mask. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal unitInterval

namespace LevyProbe

/-- The original floored mask, the rigidity exponent, and the exact wider
classical band give the two label halos and the required error budget. -/
theorem eventually_shortRange_nativeOmittedGap_geometry
    {ξ ωℓ ωA ωW q Cgap : ℝ} (hξ : 0 ≤ ξ) (hξℓ : ξ < ωℓ)
    (hℓA : ωℓ ≤ ωA) (hAW : ωA < ωW) (hq : 0 < q) (hCgap : 0 < Cgap) :
    ∀ᶠ n : ℕ in atTop, ∀ (k₀ : ℕ) (W : ℝ)
      (lo hi origin il iu : Fin n)
      (hLo : (lo.val:ℝ) = (origin.val:ℝ)-(k₀:ℝ))
      (hHi : (hi.val:ℝ) = (origin.val:ℝ)+(k₀:ℝ)),
      let N := (n:ℝ)
      let k := ⌊N^ωℓ⌋₊
      let cut := ⌊q*(k₀:ℝ)⌋₊
      let left := origin.val-cut
      let right := origin.val+cut
      N^ωW ≤ W → W ≤ (k₀:ℝ) → q*(k₀:ℝ) ≤ W/2 →
      (∀ i : Fin n, i ∈ Icc il iu ↔ |(i.val:ℝ)-(origin.val:ℝ)| ≤ W) →
      1 ≤ k ∧ left ≤ right ∧ il.val+k ≤ left ∧ right+k ≤ iu.val ∧
      4*(N^ξ/N) ≤ (1/(N*Cgap))*(k:ℝ) := by
  have hℓ := hξ.trans_lt hξℓ
  have hW := hℓ.trans_le hℓA |>.trans hAW
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRange_native_maskGuards hℓ hℓA hAW hq,
    eventually_shortRangeConstant_le_nat_rpow 2 hW,
    eventually_shortRangeConstant_le_nat_rpow 2 hℓ,
    eventually_shortRangeConstant_le_nat_rpow (8*Cgap) (sub_pos.mpr hξℓ)] with
    n hn hMask hWpow hKpow hSmall
  intro k₀ W lo hi origin il iu hLo hHi N k cut left right hWide hWk hFrac hBand
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hW₂ : 2 ≤ W := hWpow.trans hWide
  obtain ⟨hk,_,hHalo⟩ := hMask k₀ W hWide hWk hFrac
  obtain ⟨hLower,_,_,_⟩ := shortRange_wide_rankBand_geometry lo hi origin hLo hHi hW₂ hWide hWk
  obtain ⟨hIl,hIu,_,_⟩ := shortRange_wide_rankEndpoints lo hi origin il iu hLo hHi hW₂ hWk hBand
  have hCut : cut+k ≤ ⌊W⌋₊ := hHalo
  refine ⟨hk,?_,?_,?_,?_⟩
  · dsimp only [left,right]
    omega
  · dsimp only [left]
    omega
  · dsimp only [right]
    omega
  have hScale : (8*Cgap)*N^ξ ≤ N^ωℓ := by
    change 8*Cgap ≤ N^(ωℓ-ξ) at hSmall
    have hh := mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hN.le ξ)
    rwa [← Real.rpow_add hN,sub_add_cancel] at hh
  have hFloor : N^ωℓ/2 ≤ (k:ℝ) := half_le_natFloor_of_two_le hKpow
  have hGuard : 4*Cgap*N^ξ ≤ (k:ℝ) := by linarith only [hScale,hFloor]
  rw [one_div,← div_eq_inv_mul]
  apply (le_div_iff₀ (mul_pos hN hCgap)).2
  calc
    4*(N^ξ/N)*(N*Cgap) = 4*Cgap*N^ξ := by field_simp
    _ ≤ (k:ℝ) := hGuard

/-- The actual selected full trajectories have the same deterministic positive
omitted-pair gap for every label and time on the original wide good set.
The proof reads the exact classical positions from the native-first observed
seed and uses the original contiguous anchor band even for distant ranks. -/
theorem ae_shortRange_nativeSelected_omittedGaps
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (u : UpperEntries n) (t₀ : ℝ≥0)
    {R T : ℝ≥0} (hTR : T ≤ R) (H : Ω → DysonWindowPath n R)
    (S : (Fin n → ℝ) × DysonWindowPath n R → DysonWindowPath n R)
    (il iu : Fin n) (left right k : ℕ) (hk : 1 ≤ k) (hMiddle : left ≤ right)
    (hLeft : il.val+k ≤ left) (hRight : right+k ≤ iu.val)
    {ξ r c D b U P₀ ρ₀ Cgap p : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hD : 0 < D) (hCgap : D ≤ Cgap)
    (hError : 4*((n:ℝ)^ξ/(n:ℝ)) ≤ (1/((n:ℝ)*Cgap))*(k:ℝ))
    (common : Set (Ω × UpperEntries n)) (hCommon : MeasurableSet common) :
    let Ω₀ := Ω × UpperEntries n
    let Q := P.prod (goe n)
    let N := (n:ℝ)
    let Time := Icc (0:ℝ) (T:ℝ)
    let x₀ := matrixBrownianShiftedEigenvalues B u t₀ 0
    let start (w : Ω₀) (a : I) := dysonGOEInterpolatedStart x₀ a.val w
    let obs := dysonRankProductStartEntries B u t₀
    let Z (w : Ω₀) (a : I) := restrictDysonWindowPath (NNReal.coe_le_coe.mpr hTR) (S (start w a,H w.1))
    let δ := (1/(N*Cgap))*(k:ℝ)/2
    (∀ᵐ w ∂Q, ∀ a : I, ((start w a,H w.1),S (start w a,H w.1)) ∈
      dysonWindowSolutionGraph n (NNReal.coe_nonneg R)) →
    ∀ (pos : ((UpperEntries n × UpperEntries n) × I) → Fin n → C(Time,ℝ))
      (μ : Ω₀ × I → Measure ℝ) (hμ : ∀ s, IsProbabilityMeasure (μ s)) (init : I → Fin n → ℝ),
    (∀ w ∈ common, ∀ a : I,
      let _ := hμ (w,a)
      let rank (i : Fin n) := ((i.val:ℝ)+p)/N
      let γ (t : ℝ) (i : Fin n) := classicalSpectralLocation
        (fun e => (freeSpectralMeasureLaw (μ (w,a)) t).real (Iic e)) (rank i)
      CanonicalMixedBulkWindow (μ (w,a)) 0 r (T:ℝ) (t₀:ℝ) c D b U P₀ ρ₀ ∧
      (∀ i ∈ Icc il iu, CanonicalMixedInnerAnchorData (μ (w,a)) 0 r (T:ℝ) (rank i) (init a i)) ∧
      ∀ t : Time, ∀ i ∈ Icc il iu,
        pos (obs w,a) i t = γ t.val i ∧ |Z w a t i-pos (obs w,a) i t| ≤ N^ξ/N) →
    0 < δ ∧ ∀ᵐ w ∂(Q.restrict common), ∀ (a : I) t i,
      ∀ j ∈ Finset.univ \ shortRangeIndexNeighbors left right k i, i ≠ j →
        δ ≤ |Z w a t i-Z w a t j| := by
  intro Ω₀ Q N Time x₀ start obs Z δ hGraph pos μ hμ init hFrame
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt il.isLt)
  have hCg : 0 < Cgap := hD.trans_le hCgap
  have hNk : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  refine ⟨by unfold δ; positivity,?_⟩
  filter_upwards [ae_mono Measure.restrict_le_self hGraph,ae_restrict_mem hCommon] with w hGraph hGood a t i j hj hij
  let _ : IsProbabilityMeasure (μ (w,a)) := hμ (w,a)
  obtain ⟨hBulk,hAnchors,hTable⟩ := hFrame w hGood a
  let Γ := dysonWindowPack n (T:ℝ) (pos (obs w,a))
  have hRanks := shortRange_nativeClassicalGeometry (μ (w,a)) hr hc hD (le_refl (1/c)) hCgap
    hBulk Γ (init a) t hAnchors (fun k hk => (hTable t k hk).1)
  let t' : Icc (0:ℝ) (R:ℝ) := ⟨t.val,t.property.1,t.property.2.trans (NNReal.coe_le_coe.mpr hTR)⟩
  have hOrder : StrictMono (Z w a t) := by
    have h := (hGraph a).2.strictMono t'.val t'.property
    rw [extendDysonWindowPath_of_mem _ (S (start w a,H w.1)) t'.property] at h
    exact h
  refine abs_particle_gap_ge_of_omitted_neighbors hij hMiddle hLeft hRight hj hk
    (Z w a t) (Γ t) (hOrder) (by positivity) hError (fun k hk => (hTable t k hk).2) ?_
  intro k l hk hl
  have h := ((hRanks.2 k hk l hl).2)
  rw [one_div,← div_eq_inv_mul]
  exact (div_le_iff₀ (mul_pos hN hCg)).mpr (h.trans_eq (mul_comm _ _))

end LevyProbe
