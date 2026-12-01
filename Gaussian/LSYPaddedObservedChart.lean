module

public import Gaussian.LSYPaddedNativeChartProvenance
public import Gaussian.FreeSpectralMeasureDistribution
public import Gaussian.DysonSolutionPathSpace
public import Gaussian.DysonWindowCenterQuantileTime
public import Gaussian.LSYMixedInterpolationChartData

/-! The sampled padded chart and its native source on the same good event. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- Exact native chart provenance and the sampled initial data for both
endpoints of the same enlarged interpolation. -/
structure LSYPaddedObservedChart {n : ℕ} {Ω : Type*}
    (u : UpperEntries (n+1)) (t₀ G : ℝ) (center : Bool → Fin (n+1))
    (lo hi origin : Fin (2*n+1)) (X Y : ℝ → ℝ)
    (start : Bool → Ω → Fin (2*n+1) → ℝ) (good : Set Ω)
    (margin β ξ ωA small : ℝ) : Prop where
  native : LSYPaddedNativeChartProvenance u t₀ G center lo hi X Y
  endpoints : ∀ α ∈ Icc (0:ℝ) 1,
    let ψ := affineSpectralPosition Y (fun x => X x-Y x) α
    let Gp := dysonPaddedEnergyScale n*G
    ψ lo ≤ -(margin*Gp) ∧ margin*Gp ≤ ψ hi
  ordered_start : ∀ ω ∈ good, ∀ b : Bool, Monotone (start b ω)
  match_start : ∀ ω ∈ good, ∀ (b : Bool) (i : Fin (2*n+1)), i ∈ Icc lo hi →
    |start b ω i-(if b then X else Y) i| ≤ ((2*n+1:ℕ):ℝ)^(β-1)
  smooth_chart : ∃ l L B₁ B₂ : ℝ,
    0 < l ∧ 0 < L ∧ 0 ≤ B₁ ∧ B₁ ≤ small ∧ 0 ≤ B₂ ∧
    LSYMixedInterpolationChartData lo hi origin
      (fun α => affineSpectralPosition Y (fun x => X x-Y x) α)
      (dysonPaddedEnergyScale n*t₀) l L B₁ B₂ (semicircleDensity 0)
  core_interior : ∀ ω ∈ good, ∀ i : Fin (2*n+1),
    Nat.dist i.val origin.val ≤ ⌊((2*n+1:ℕ):ℝ)^ωA⌋₊ → (i:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ)
  local_displacement : ∀ ω ∈ good, ∀ i : Fin (2*n+1),
    Nat.dist i.val origin.val ≤ ⌊((2*n+1:ℕ):ℝ)^ωA⌋₊ →
    |start true ω i-start false ω i| ≤ small*((2*n+1:ℕ):ℝ)^(ξ-1)

/-- The measured center is the particular rank of the physical reference law.
Its scalar rate differentiates that same closed-time center. -/
structure LSYPaddedObservedCenter (μ : Measure ℝ) {T : ℝ} (hT : 0 ≤ T) (rank : ℝ)
    (γ rate : C(Icc (0:ℝ) T,ℝ)) : Prop where
  probability : IsProbabilityMeasure μ
  exact_rank :
    let _ := probability
    ∀ t : Icc (0:ℝ) T, γ t = classicalSpectralLocation
      (fun e => (freeSpectralMeasureLaw μ t.val).real (Iic e)) rank
  zero : γ ⟨0,le_rfl,hT⟩ = 0
  derivative : ∀ t : Icc (0:ℝ) T,
    HasDerivWithinAt (fun s => γ (projIcc 0 T hT s)) (-(rate t)) (Icc 0 T) t.val

/-- Subtracting the rate primitive subtracts the exact measured physical center. -/
theorem LSYPaddedObservedCenter.centeredByRate_apply {μ : Measure ℝ} {n : ℕ} {T : ℝ}
    {hT : 0 ≤ T} {rank : ℝ} {γ rate : C(Icc (0:ℝ) T,ℝ)}
    (h : LSYPaddedObservedCenter μ hT rank γ rate) (Z : DysonWindowPath n T)
    (t : Icc (0:ℝ) T) (i : Fin n) : dysonWindowCenteredByRate hT Z rate t i = Z t i-γ t := by
  let g (s : ℝ) := γ (projIcc 0 T hT s)
  have hC : Continuous g := γ.continuous.comp continuous_projIcc
  have hDer (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) :
      HasDerivAt g (-rate ⟨s,Ioo_subset_Icc_self hs⟩) s :=
    (h.derivative ⟨s,Ioo_subset_Icc_self hs⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hF := dysonWindowCenteredByRate_eq_sub_quantile_displacement hT Z rate hC.continuousOn hDer t i
  have hZero : g 0 = 0 := by
    dsimp only [g]
    rw [projIcc_of_mem hT (left_mem_Icc.2 hT)]
    exact h.zero
  have hTime : g t.val = γ t := by dsimp only [g]; rw [projIcc_of_mem hT t.property]
  simpa only [hZero,hTime,sub_zero] using hF

end LevyProbe
