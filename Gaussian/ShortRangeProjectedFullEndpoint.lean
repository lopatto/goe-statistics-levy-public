module

public import Gaussian.ShortRangeRankTimeProjection

/-! A projected homogeneous comparison transfers from shortened to centered full endpoints. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

/-- The two shortened-to-full errors add to the projected endpoint error, uniformly
on the chosen ranks and compact run of times. -/
theorem norm_shortRangeProjectedFullEndpoint_sub_le
    {n : ℕ} {T : ℝ} {K ι : Type*} [TopologicalSpace K] [CompactSpace K] [Fintype ι]
    (τ : C(K,Icc (0:ℝ) T)) (rank : ι → Fin n)
    {X₀ X₁ Y₀ Y₁ : DysonWindowPath n T} (target : C(K,ι → ℝ))
    {ε₀ ε₁ : ℝ} (h₀ : ‖X₀-Y₀‖ ≤ ε₀) (h₁ : ‖X₁-Y₁‖ ≤ ε₁) :
    ‖shortRangeRankTimeProjection τ rank (X₁-X₀)-target‖ ≤
      ε₁+ε₀+‖shortRangeRankTimeProjection τ rank (Y₁-Y₀)-target‖ := by
  let L := shortRangeRankTimeProjection τ rank
  have he : L (X₁-X₀)-target = (L (X₁-Y₁)-L (X₀-Y₀))+(L (Y₁-Y₀)-target) := by
    simp only [map_sub]
    abel
  change ‖L (X₁-X₀)-target‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_shortRangeRankTimeProjection_apply_le τ rank _).trans h₁)
    ((norm_shortRangeRankTimeProjection_apply_le τ rank _).trans h₀))) le_rfl)

/-- The same transfer adds the probabilities of failure of the two analytic inputs. -/
theorem measure_shortRangeProjectedFullEndpoint_error_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} {T : ℝ} {K ι : Type*} [TopologicalSpace K] [CompactSpace K] [Fintype ι]
    (τ : C(K,Icc (0:ℝ) T)) (rank : ι → Fin n)
    (X₀ X₁ Y₀ Y₁ : Ω → DysonWindowPath n T) (target : Ω → C(K,ι → ℝ))
    {ε₀ ε₁ error : ℝ} (good : Set Ω) {p₀ p₁ : ℝ≥0∞} (hGood : P goodᶜ ≤ p₀)
    (hClose : ∀ ω ∈ good, ‖X₀ ω-Y₀ ω‖ ≤ ε₀ ∧ ‖X₁ ω-Y₁ ω‖ ≤ ε₁)
    (hShort : P {ω | error < ‖shortRangeRankTimeProjection τ rank (Y₁ ω-Y₀ ω)-target ω‖} ≤ p₁) :
    P {ω | ε₁+ε₀+error < ‖shortRangeRankTimeProjection τ rank (X₁ ω-X₀ ω)-target ω‖} ≤ p₀+p₁ := by
  let bad := {ω | error < ‖shortRangeRankTimeProjection τ rank (Y₁ ω-Y₀ ω)-target ω‖}
  have hSub : {ω | ε₁+ε₀+error < ‖shortRangeRankTimeProjection τ rank (X₁ ω-X₀ ω)-target ω‖} ⊆
      goodᶜ ∪ bad := by
    intro ω hw
    by_cases hω : ω ∈ good
    · apply Set.mem_union_right
      obtain ⟨h₀,h₁⟩ := hClose ω hω
      have hb := norm_shortRangeProjectedFullEndpoint_sub_le τ rank (target ω) h₀ h₁
      change ε₁+ε₀+error < ‖shortRangeRankTimeProjection τ rank (X₁ ω-X₀ ω)-target ω‖ at hw
      exact lt_of_add_lt_add_left (hw.trans_le hb)
    · exact Set.mem_union_left _ hω
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add hGood hShort))

end LevyProbe
