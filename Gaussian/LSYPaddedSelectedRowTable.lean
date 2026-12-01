module

public import Gaussian.ShortRangeComparisonGridReadiness
public import Gaussian.ShortRangeComparisonAugmentedRowTable
public import Gaussian.LSYNativeEndpointStrictPowers
public import Gaussian.TruncatedCauchyLabelRowMass
public import Gaussian.DysonPaddedBroadLower
public import Gaussian.GOECount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The padded fixed-label row table on the chosen closed-time frame. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal Matrix unitInterval

namespace LevyProbe

/-- The normalized padded frame, already selected on the augmented carrier,
has the three original cutoff kernel row estimates at every fixed label.
The row mass and the geometric count are independent of the random sample. -/
theorem exists_eventually_lsy_paddedSelected_row_table
    {ω₀ ω₁ qstar C Cgap Alog Blog Lgrid D Dfar : ℝ}
    (hω₀₁ : ω₀ ≤ 1) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/2)
    (hqstar : 0 < qstar) (hGap : 0 < Cgap) (hGapC : Cgap ≤ C)
    (hAlog : 0 ≤ Alog) (hBlog : 0 ≤ Blog) (hDfar : 0 ≤ Dfar) :
    let gap := ω₀/2-ω₁
    let εa := min (ω₁/120) (gap/64)
    let ωℓ := ω₁+3*εa
    let ωA := (ωℓ+ω₀/2)/2
    let ωW := (ωA+ω₀/2)/2
    let η := min εa (ωA-ωℓ)/256
    let εcut := εa/2
    let εb := εa/4
    ∃ Centry Cmid row : ℝ, 0 < Centry ∧ 0 < Cmid ∧ 0 < row ∧
      ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
        (Q : Measure Ω) [IsProbabilityMeasure Q] (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m),
        let dim := 2*n+1
        ∀ (il iu : Fin dim) (T : ℝ≥0) (k₀ K : ℕ),
        let N := (dim:ℝ)
        let origin := dysonPaddedMiddle n
        let ℱ := dysonAugmentedFiltration Q m hm
        let hT₀ := NNReal.coe_nonneg T
        let I₀ := Icc (0:ℝ) (T:ℝ)
        let t₁ := N^(ω₁-1)
        let t₂ := N^(-(4*εa))*t₁
        let cut := ⌊qstar*(k₀:ℝ)⌋₊
        let left := origin.val-cut
        let right := origin.val+cut
        let ell := ⌊N^ωℓ⌋₊
        let coreWidth := ⌊N^ωA⌋₊
        let core := shortRangeIndexBlock origin coreWidth
        let near := shortRangeIndexBlock origin ⌊N^(ω₁+εcut)⌋₊
        let ext := Finset.univ.filter (fun i : Fin dim => coreWidth < Nat.dist i.val origin.val)
        let J := shortRangeIndexNeighbors (n:=dim) left right ell
        let ρ := (semicircleDensity 0).toNNReal
        let cutoff := (N^ωℓ*(N*(ρ:ℝ))⁻¹).toNNReal
        let Q₀ (i j : Fin dim) := N⁻¹*truncatedCauchyLabelDensity t₁.toNNReal ρ cutoff
          (((i.val:ℝ)-(j.val:ℝ))/N)
        let entry := Centry*N^(-εa)/(N*t₁)
        let mid := Cmid*N^(-εcut)
        let far := N^(-Dfar)
        2*t₁ ≤ (T:ℝ) → (T:ℝ) ≤ 10*N^ω₁/N → N^ωW ≤ (k₀:ℝ) →
        K ≤ origin.val → origin.val+K < dim → cut+ell ≤ K →
        (∀ i : Fin dim, i.val ∈ Icc (origin.val-K) (origin.val+K) ↔ i ∈ Icc il iu) →
        (∀ i : Fin dim, |(i.val:ℝ)-(origin.val:ℝ)| ≤ N^(ω₀/2) → i ∈ Icc il iu) →
        ∀ (common : Set Ω) (noise : Ω → DysonWindowPath dim T) (initial : Ω → I → Fin dim → ℝ)
          (Z : Ω → I → DysonWindowPath dim T) (X F Γ : Ω × I → DysonWindowPath dim T)
          (rates : Ω × I → Fin dim → C(I₀,ℝ)) (rank : Fin dim → ℝ≥0 → Ω → ℝ),
        MeasurableSet common → Q.real commonᶜ ≤ N^(-(D+7)) → Measurable X →
        (∀ i, IsFilteredPreBrownianReal ℱ (rank i) Q) →
        (∀ s t : ℝ≥0, s ≤ t →
          let increment (w : Ω) (i : Fin dim) := rank i t w-rank i s w
          HasLaw increment (Measure.pi fun _ : Fin dim => gaussianReal 0 (t-s)) Q ∧
          Indep (ℱ s) (MeasurableSpace.comap increment inferInstance) Q) →
        (∀ᵐ w ∂Q, ∀ i, Continuous (fun t : ℝ≥0 => rank i t w)) →
        (∀ᵐ w ∂Q, ∀ t : I₀, ∀ i, noise w t i = Real.sqrt (2*N⁻¹)*rank i t.val.toNNReal w) →
        (∀ (α : I) (s : ℝ≥0) (hs : s ≤ T),
          Measurable[ℱ s] (fun w => restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (X (w,α))) ∧
          Measurable[ℱ s] (fun w => restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (F (w,α)))) →
        (∀ α : I, Measurable[ℱ 0] (fun w => Γ (w,α)) ∧ Measurable[ℱ 0] (fun w => rates (w,α))) →
        (∀ᵐ w ∂Q, ∀ α : I, F (w,α) = shortRangeExteriorForcePath J ext N (Z w α) (rates (w,α) origin)) →
        (∀ α : I, ∀ᵐ w ∂Q, AdditiveDriftWindowSolves hT₀ (shortRangeMaskedDysonRepulsion J N) (initial w α)
          (noise w+dysonWindowSignalPrimitive hT₀ (F (w,α))) (X (w,α)) ∧ ∀ t, StrictMono (X (w,α) t)) →
        (∀ α : I, ∀ᵐ w ∂Q, w ∈ common → ∀ t : I₀,
          Monotone (Γ (w,α) t) ∧ (∀ i : Fin dim, |F (w,α) t i| ≤ N+Blog*Real.log N) ∧
          (∀ i ∈ Icc il iu, |X (w,α) t i-(Γ (w,α) t i-Γ (w,α) t origin)| ≤ N^η/N ∧
            |F (w,α) t i| ≤ Alog*Real.log N ∧ |rates (w,α) i t| ≤ Blog*Real.log N) ∧
          (∀ i ∈ Icc il iu, ∀ j ∈ Icc il iu,
            |Γ (w,α) t i-Γ (w,α) t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ) ∧
            (Nat.dist i.val j.val:ℝ) ≤ (N*Cgap)*|Γ (w,α) t i-Γ (w,α) t j|) ∧
          (∀ i : Fin dim, |(i.val:ℝ)-(origin.val:ℝ)| ≤ N^(ω₀/2) →
            |Γ (w,α) t i-Γ (w,α) t origin-(((i.val:ℝ)-(origin.val:ℝ))/N)/semicircleDensity 0| ≤ Lgrid/N) ∧
          ∀ i j : Fin dim, HasDerivWithinAt
            (fun s => Γ (w,α) (projIcc 0 (T:ℝ) hT₀ s) j-Γ (w,α) (projIcc 0 (T:ℝ) hT₀ s) i)
            (rates (w,α) i t-rates (w,α) j t) I₀ t.val) →
        near ⊆ core ∧ Disjoint core ext ∧ (near.card:ℝ) ≤ 3*N^(ω₁+εcut) ∧
        (∀ i, (∑ j ∈ near, |Q₀ i j|) ≤ row) ∧
        0 ≤ entry ∧ 0 ≤ mid ∧ 0 ≤ far ∧
        ∃ sectionGood : I → Set Ω, (∀ α, MeasurableSet (sectionGood α)) ∧
          (∀ α, sectionGood α ⊆ common) ∧ (∀ α, Q.real (sectionGood α)ᶜ ≤ N^(-D)) ∧
          ∀ α (w : Ω), w ∈ sectionGood α →
            ∃ U : ℝ → ℝ → Matrix (Fin dim) (Fin dim) ℝ,
              ShortRangeKernelOn (fun t => shortRangeMaskedComparisonRate J N
                (extendDysonWindowPath hT₀ (X (w,α)) t) (extendDysonWindowPath hT₀ (X (w,α)) t)) 0 T U ∧
              ∀ t ∈ Icc (t₁-t₂) (t₁+t₂), ∀ i : Fin dim, Nat.dist i.val origin.val ≤ ⌊N^(ω₁+εb)⌋₊ →
                (∀ j ∈ near, |U 0 t i j-Q₀ i j| ≤ entry) ∧
                ((∑ j ∈ core \ near, |U 0 t i j|) ≤ mid) ∧
                ∀ s ∈ Icc (0:ℝ) t, (∑ j ∈ Finset.univ \ core, |U s t i j|) ≤ far := by
  intro gap εa ωℓ ωA ωW η εcut εb
  let εB := εa/2
  obtain ⟨hεa,hSmall,h₁ℓ,hℓA,hAW,hWHalf,hA₁,hη,_,_,_,_,_,hεb,hCut,hThreshold,_,_,hCutℓ,hSrc,_,_,_,_,_⟩ :=
    lsy_native_strict_endpoint_powers hω₀₁ hω₁ hSep
  have hAHalf : ωA < ω₀/2 := hAW.trans hWHalf
  have hℓHalf : ωℓ < ω₀/2 := hℓA.trans hAHalf
  have hεB : 0 < εB := half_pos hεa
  have hC : 0 < C := hGap.trans_le hGapC
  let ρ := (semicircleDensity 0).toNNReal
  have hρEq : (ρ:ℝ) = semicircleDensity 0 := Real.coe_toNNReal _ semicircleDensity_zero_pos.le
  have hρ : 0 < (ρ:ℝ) := hρEq ▸ semicircleDensity_zero_pos
  let floor := min (ρ:ℝ) (1/C)
  have hFloor : 0 < floor := lt_min hρ (by positivity)
  have hFloorρ : floor ≤ (ρ:ℝ) := min_le_left _ _
  have hWidthC : C ≤ 1/floor := by
    have h := one_div_le_one_div_of_le hFloor (min_le_right (ρ:ℝ) (1/C))
    simpa only [one_div,inv_inv] using h
  let grid := max 0 Lgrid
  have hGrid : 0 ≤ grid := le_max_left _ _
  let rigidFlat := max 1 (Cgap/floor)*(grid+1)
  have hFlat : 0 ≤ rigidFlat := by dsimp only [rigidFlat]; positivity
  obtain ⟨Centry,Cmid,hEntry,hMid,hTable⟩ :=
    exists_eventually_shortRangeComparison_augmented_row_table (D := D) (Dfar := Dfar) (ωW := ωW)
      hω₁ hεa hSmall hεB hℓA hA₁ hAW hqstar hC hAlog hBlog
      hεb.le hCut hCutℓ hSrc.le hThreshold hDfar hρ hFloor hGap (by norm_num : (0:ℝ) ≤ 1) hFlat
  obtain ⟨row,hRow,hRows⟩ :=
    exists_eventually_truncatedCauchyLabelDensity_native_rows (show 0 < ρ from hρ) hω₁.le h₁ℓ
  have hReadiness := eventually_ae_shortRangeComparison_ready_of_native_grid
    (ω₁:=ω₁) (ε₂:=4*εa) (B:=Blog) hAHalf hℓHalf hη.le hFloor hFloorρ hGap hGrid hBlog
  refine ⟨Centry,Cmid,row,hEntry,hMid,hRow,?_⟩
  have hMTop : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro d
    filter_upwards [eventually_ge_atTop d] with n hn
    omega
  filter_upwards [eventually_ge_atTop (2:ℕ),hMTop.eventually hTable,hMTop.eventually hRows,
    hMTop.eventually hReadiness] with n hn hTable hRows hReadiness
  intro Ω _ Q _ m hm dim il iu T k₀ K N origin ℱ hT₀ I₀ t₁ t₂ cut left right ell coreWidth core
    near ext J density cutoff Q₀ entry mid far hTmin hTmax hK₀ hK hKn hHalo hBand hNarrow
    common noise initial Z X F Γ rates rank hCommon hTail hX hBrown hFresh hRankCont hRankSignal
    hAdapt hObs hActual hSol hLocal
  have hN : 0 < N := Nat.cast_pos.mpr (by unfold dim; omega)
  have hOrigin : origin.val = (dim-1)/2 := by
    change n = (2*n+1-1)/2
    omega
  let l : Fin dim := ⟨left,(Nat.sub_le ..).trans_lt origin.isLt⟩
  let r : Fin dim := ⟨right,by unfold right; omega⟩
  let x (α : I) (w : Ω) := X (w,α)
  let f (α : I) (w : Ω) := F (w,α)
  let γ (α : I) (w : Ω) := Γ (w,α)
  let rates' (α : I) (w : Ω) := rates (w,α)
  let reference (α : I) (s : ℝ) (w : Ω) (i : Fin dim) :=
    Γ (w,α) (projIcc 0 (T:ℝ) hT₀ s) i-Γ (w,α) (projIcc 0 (T:ℝ) hT₀ s) origin
  have hNarrow' (i : Fin dim) (hi : |(i.val:ℝ)-(origin.val:ℝ)| ≤ N^(ω₀/2)) :
      i.val ∈ Icc (origin.val-K) (origin.val+K) := (hBand i).mpr (hNarrow i hi)
  have hTail' : Q commonᶜ ≤ ENNReal.ofReal (N^(-(D+7))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q commonᶜ)]
    exact ENNReal.ofReal_le_ofReal hTail
  have hSection (α : I) := by
    have hFrame := by
      refine hReadiness Q (x α) (f α) (fun w => Z w α) (γ α) (fun w => rates (w,α) origin)
        l r origin (origin.val-K) (origin.val+K) common hNarrow'
        ((hSol α).mono fun _ hw => hw.2) (hActual.mono fun _ hw => hw α) ?_
      filter_upwards [hLocal α] with w hw hGood t
      obtain ⟨_,hGlobal,hRig,hSpacing,hGridExact,_⟩ := hw hGood t
      refine ⟨hGlobal,fun i hi => (hRig i ((hBand i).mp hi)).1,?_,?_⟩
      · intro i j hi hj
        obtain ⟨hUpper,hLower⟩ := hSpacing i ((hBand i).mp hi) j ((hBand j).mp hj)
        exact ⟨hUpper.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hWidthC hN.le)
          (Nat.cast_nonneg _)),hLower⟩
      · intro i hi
        rw [hρEq]
        exact (hGridExact i hi).trans (div_le_div_of_nonneg_right (le_max_right _ _) hN.le)
    have hData : ∀ᵐ w ∂Q, w ∈ common → ∀ t : I₀, Monotone (Γ (w,α) t) ∧
        (∀ i : Fin dim, i.val ∈ Icc (origin.val-K) (origin.val+K) →
          |X (w,α) t i-(Γ (w,α) t i-Γ (w,α) t origin)| ≤ N^η/N ∧
          |F (w,α) t i| ≤ Alog*Real.log N ∧ |rates (w,α) i t| ≤ Blog*Real.log N) ∧
        (∀ i j : Fin dim, i.val ∈ Icc (origin.val-K) (origin.val+K) → j.val ∈ Icc (origin.val-K) (origin.val+K) →
          |Γ (w,α) t i-Γ (w,α) t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ) ∧
          (Nat.dist i.val j.val:ℝ) ≤ N*C*|Γ (w,α) t i-Γ (w,α) t j|) ∧
        ∀ i j : Fin dim, HasDerivWithinAt
          (fun s => Γ (w,α) (projIcc 0 (T:ℝ) hT₀ s) j-Γ (w,α) (projIcc 0 (T:ℝ) hT₀ s) i)
          (rates (w,α) i t-rates (w,α) j t) I₀ t.val := by
      filter_upwards [hLocal α] with w hw hGood t
      obtain ⟨hMono,_,hRig,hSpacing,_,hDeriv⟩ := hw hGood t
      refine ⟨hMono,fun i hi => hRig i ((hBand i).mp hi),?_,hDeriv⟩
      intro i j hi hj
      obtain ⟨hUpper,hLower⟩ := hSpacing i ((hBand i).mp hi) j ((hBand j).mp hj)
      exact ⟨hUpper,hLower.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hGapC hN.le) (abs_nonneg _))⟩
    have hSectionMeas : Measurable (fun w : Ω => (w,α)) := measurable_id.prodMk measurable_const
    exact hTable Q m hm T k₀ K origin hTmin hTmax hK₀ hK hKn hHalo l r hOrigin rfl rfl
      (x α) noise (f α) (γ α) (rates' α) (fun w => initial w α) rank common
      (hX.comp hSectionMeas) (hObs α).1 (hObs α).2 hCommon hTail'
      hBrown (fun s t hst => (hFresh s t hst).1) (fun s t hst => (hFresh s t hst).2)
      hRankCont hRankSignal (hSol α) (fun s hs => (hAdapt α s hs).1) (fun s hs => (hAdapt α s hs).2)
      hData (reference α) hFrame
  have hCore : Disjoint core ext := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hext
    have hDist : Nat.dist origin.val j.val ≤ coreWidth := (Finset.mem_filter.mp hj).2
    rw [Nat.dist_comm] at hDist
    exact (not_lt_of_ge hDist) (Finset.mem_filter.mp hext).2
  have hChosen (α : I) := (hSection α).2.2
  choose sectionGood hSectionMeas hSectionSub hSectionP hSectionKernel using hChosen
  refine ⟨(hSection 0).1,hCore,(hSection 0).2.1,fun i => hRows i near,
    by positivity,by positivity,by positivity,sectionGood,hSectionMeas,hSectionSub,?_,?_⟩
  · intro α
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hSectionP α)
    change (Q (sectionGood α)ᶜ).toReal ≤ (ENNReal.ofReal (N^(-D))).toReal at h
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hN.le (-D))] at h
  · intro α w hw
    obtain ⟨hKernel,hBounds⟩ := hSectionKernel α w hw
    refine ⟨_,hKernel,?_⟩
    intro t ht i hi
    exact hBounds i hi t ht

/-- The padded trace and confinement estimates have three inverse-power
tails. One extra power in their requested probability allows the comparison
to use a single common frame estimate. -/
theorem lsy_padded_row_common_tail_le {M D probability : ℝ} (hM : 3 ≤ M)
    (h : probability ≤ M^(-(D+8+2))+M^(-(D+8+2))+M^(-(D+8))) :
    probability ≤ M^(-(D+7)) := by
  have hM₁ : 1 ≤ M := (by norm_num : (1:ℝ) ≤ 3).trans hM
  have hM₀ : 0 < M := zero_lt_one.trans_le hM₁
  have hSmall : M^(-(D+8+2)) ≤ M^(-(D+8)) :=
    Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith)
  calc
    _ ≤ M^(-(D+8))+M^(-(D+8))+M^(-(D+8)) := h.trans (add_le_add (add_le_add hSmall hSmall) le_rfl)
    _ = 3*M^(-(D+8)) := by ring
    _ ≤ M*M^(-(D+8)) := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hM₀.le _)
    _ = _ := by nth_rw 1 [← Real.rpow_one M]; rw [← Real.rpow_add hM₀]; congr 1; ring

end LevyProbe
