module

public import Gaussian.LSYSelectedShiftCollapse
public import Gaussian.DysonSolutionGraph
public import Gaussian.AffineSpectralMeasure

/-! The native or padded selected starting pair has the exact cutoff-primitive shift. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators NNReal unitInterval

namespace LevyProbe

/-- The finite clamped chart is ordered globally and keeps the actual
classical positions on every label used in the selected near sum. -/
theorem lsyShift_clippedChart_monotone_and_eq
    {n : ℕ} {lo hi : Fin n} (h : lo ≤ hi) {f : ℝ → ℝ}
    (hF : StrictMonoOn f (Icc (lo:ℝ) (hi:ℝ))) :
    let a (j : Fin n) := f ((projIcc lo hi h j).val:ℝ)
    Monotone a ∧ ∀ j ∈ Icc lo hi, a j = f j := by
  intro a
  constructor
  · intro i j hij
    have hh (k : Fin n) : ((projIcc lo hi h k).val:ℝ) ∈ Icc (lo:ℝ) (hi:ℝ) := by
      obtain ⟨hL,hR⟩ := (projIcc lo hi h k).property
      exact ⟨by exact_mod_cast hL,by exact_mod_cast hR⟩
    apply hF.monotoneOn (hh i) (hh j)
    exact_mod_cast (monotone_projIcc h hij : projIcc lo hi h i ≤ projIcc lo hi h j)
  · intro j hj
    change f ((projIcc lo hi h j).val:ℝ) = f j
    rw [projIcc_of_mem h hj]

/-- The true starting pair and classical initial ranks in one selected
dimension supply the shift statistic without any new stochastic selection.
The same result applies to the normalized padded carrier, using its own
full starting arrays and common rank center. -/
theorem exists_eventually_lsy_selectedMeasuredShift
    {ρ : ℝ≥0} (hρ : 0 < ρ)
    {B₁ τ M ω₀ ω₁ ωℓ κ εcut ξ εobs : ℝ}
    (hB₁ : 0 ≤ B₁) (hτ : 0 < τ) (hM : 0 ≤ M)
    (hω₁ : 0 < ω₁) (hDrift : ω₁ < ωℓ) (hκ : 0 < κ) (hCut : κ < εcut)
    (hξ : 0 ≤ ξ) (hTail : ξ < κ) (hObs : ξ+εobs < ω₁)
    (hQuad : κ+2*ξ < ω₁) (hRefs : κ < ω₀-2*(ω₁+κ)) (hWindow : 2*(ω₁+εcut) ≤ ω₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let time := Real.toNNReal (N^(ω₁-1))
      let cutoff := Real.toNNReal (N^ωℓ*(N*(ρ:ℝ))⁻¹)
      let r := N^(ω₁+κ)/N
      let outer := ⌊N^(ω₁+εcut)⌋₊
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (common : Set Ω)
        (origin lo hi : Fin n) (h : lo ≤ hi), outer ≤ origin.val → origin.val+outer < n →
      ∀ {t₀ l L B₂ R : ℝ} (hR : 0 ≤ R) (ψ : ℝ → ℝ → ℝ),
      LSYMixedInterpolationChartData lo hi origin ψ t₀ l L B₁ B₂ (ρ:ℝ) →
      τ*N^(ω₀-1) ≤ t₀ →
      ∀ (x y : Ω → Fin n → ℝ) (H : Ω → DysonWindowPath n R)
        (S : (Fin n → ℝ) × DysonWindowPath n R → DysonWindowPath n R),
      let near := shortRangeIndexBlock origin outer
      let p := truncatedCauchyLabelDensity time ρ cutoff
      let f := cutoffShiftPrimitive (fun u => scaledShiftCutoff r ((ρ:ℝ)*u))
        (truncatedCauchyLebesgueDensity time ρ cutoff)
      let a (j : Fin n) := ψ 1 ((projIcc lo hi h j).val:ℝ)
      let b (j : Fin n) := ψ 0 ((projIcc lo hi h j).val:ℝ)
      let ζX (w : Ω) := ∑ j : Fin n, (f (x w j)-f (a j))
      let ζY (w : Ω) := ∑ j : Fin n, (f (y w j)-f (b j))
      let d (w : Ω) (α : I) := affineSpectralPosition (y w) (fun j => x w j-y w j) α.val
      let Z (w : Ω) (α : I) := S (d w α,H w)
      (∀ j ∈ near, (j:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ)) →
      (∀ᵐ w ∂(Q.restrict common), ∀ α : I, ((d w α,H w),Z w α) ∈ dysonWindowSolutionGraph n hR) →
      (∀ᵐ w ∂(Q.restrict common), ∀ α : I, ∀ j ∈ near,
        |Z w α ⟨0,le_rfl,hR⟩ j-ψ α.val j| ≤ M*N^(ξ-1)) →
      ∀ᵐ w ∂(Q.restrict common), ∀ i : Fin n, |(i:ℝ)-(origin:ℝ)| ≤ N^εobs →
        |(N*(ρ:ℝ))*(∑ j ∈ near, (N⁻¹*p (((i:ℝ)-(j:ℝ))/N))*(x w j-y w j))-(ζX w-ζY w)| ≤ C*N^(-c) := by
  obtain ⟨C,c,hC,hc,hCollapse⟩ :=
    exists_eventually_lsy_selectedShift_collapse hρ hB₁ hτ hM hω₁ hDrift hκ hCut hξ hTail hObs hQuad hRefs hWindow
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [hCollapse] with n hCollapse
  intro N time cutoff r outer Ω _ Q common origin lo hi h hLeft hRight t₀ l L B₂ R hR ψ hChart hSource
    x y H S near p f a b ζX ζY d Z hNear hGraph hMatch
  have hOne : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hZero : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨ha,hA⟩ := lsyShift_clippedChart_monotone_and_eq h (hChart.chart 1 hOne).1
  obtain ⟨hb,hB⟩ := lsyShift_clippedChart_monotone_and_eq h (hChart.chart 0 hZero).1
  filter_upwards [hGraph,hMatch] with w hw hMatch
  let zeroTime : Icc (0:ℝ) R := ⟨0,le_rfl,hR⟩
  have hStart (α : I) : Z w α zeroTime = d w α :=
    (extendDysonWindowPath_of_mem hR (Z w α) zeroTime.property).symm.trans (hw α).1
  have hX : Z w 1 zeroTime = x w := by
    rw [hStart]
    funext i
    simp [d,affineSpectralPosition]
  have hY : Z w 0 zeroTime = y w := by
    rw [hStart]
    funext i
    simp [d,affineSpectralPosition]
  have hOrder (α : I) : StrictMono (Z w α zeroTime) := by
    have h := (hw α).2.strictMono 0 zeroTime.property
    rwa [extendDysonWindowPath_of_mem hR (Z w α) zeroTime.property] at h
  have hx : Monotone (x w) := hX ▸ (hOrder 1).monotone
  have hy : Monotone (y w) := hY ▸ (hOrder 0).monotone
  have hData (j : Fin n) (hj : j ∈ near) : (j:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) ∧
      a j = ψ 1 j ∧ b j = ψ 0 j ∧ |x w j-a j| ≤ M*N^(ξ-1) ∧ |y w j-b j| ≤ M*N^(ξ-1) := by
    have hChartMem := hNear j hj
    have hJ : j ∈ Icc lo hi := ⟨by exact_mod_cast hChartMem.1.le,by exact_mod_cast hChartMem.2.le⟩
    have hA' : a j = ψ 1 j := hA j hJ
    have hB' : b j = ψ 0 j := hB j hJ
    refine ⟨hChartMem,hA',hB',?_,?_⟩
    · rw [hA',← hX]
      exact hMatch 1 j hj
    · rw [hB',← hY]
      exact hMatch 0 j hj
  intro i hi'
  have hExact := hCollapse origin lo hi hLeft hRight ψ hChart hSource (x w) (y w) a b hx hy ha hb hData i hi'
  have hStat : (∑ j : Fin n, ((f (x w j)-f (a j))-(f (y w j)-f (b j)))) = ζX w-ζY w := by
    unfold ζX ζY
    rw [Finset.sum_sub_distrib]
  rwa [hStat] at hExact

end LevyProbe
