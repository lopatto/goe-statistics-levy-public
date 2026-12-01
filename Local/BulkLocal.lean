module

public import Local.BulkBootstrapGrid
import Local.BulkBootstrapRates
import Local.BulkBootstrapStep
import Local.BulkStart

/-! The bulk intermediate local law in the original away-from-zero corridor. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- `localalpha12`, `localz1z0`: the original intermediate bulk local law for the removed matrix. -/
theorem bulkLocal : BulkLocal := by
  intro α ha ha₂
  have hα : α ∈ Ioo 1 2 := ⟨ha,ha₂⟩
  obtain ⟨H,hH,hStart⟩ := exists_bulkHighPointGood hα
  refine ⟨H,zero_lt_one.trans hH,?_⟩
  intro p law lo hi q hlo hzero haq hqν
  have hq : 0 < q := (mul_pos (sub_pos.mpr ha₂) (p.ρ_pos.trans p.ρ_lt_ν)).trans haq
  let κ := bulkBootstrapKappa p q
  obtain ⟨hκ,hκ₁,hκ₃,hκ₄,hκ₅⟩ := bulkBootstrapKappa_bounds hα p haq hqν
  have hSeed₀ := hStart p law q κ hq.le hκ hκ₄ hκ₅ hκ₃
  obtain ⟨A,hA,hStep⟩ := eventually_bulkPoint_step hα p law hzero hq.le hqν
    (zero_lt_one.trans hH) hκ hκ₄ hκ₅ hκ₃
  let C := max 4 (max 1 A)
  have hC : 0 < C := (by norm_num : (0:ℝ) < 4).trans_le (le_max_left _ _)
  have hC₁ : 1 ≤ C := (le_max_left 1 A).trans (le_max_right _ _)
  have hC₄ : 4 ≤ C := le_max_left _ _
  have hCA : A ≤ C := (le_max_right 1 A).trans (le_max_right _ _)
  have hPoint : BulkPointwiseBootstrap p law lo hi q H κ := by
    refine ⟨C,hC,?_⟩
    filter_upwards [hSeed₀,hStep] with n hBase hStep
    intro μ N bad fail E hE
    constructor
    · refine (hBase E).trans ?_
      apply mul_le_mul hC₄ _ (Real.exp_nonneg _) hC.le
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_le_neg_iff]
      exact div_le_self (sq_nonneg _) hC₁
    · intro η η₀ hFloor hDown hTop hMove hPrev
      refine (hStep E hE η η₀ hFloor hDown hTop hMove hPrev).trans ?_
      apply mul_le_mul hCA _ (Real.exp_nonneg _) hC.le
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hA hCA
  exact ⟨κ,hκ,removalLocalLaw_of_bulkPointwiseBootstrap ha ha₂ p law hlo hq
    (hqν.trans p.ν_lt_half) hH hκ hκ₁ hPoint⟩

end LevyProbe
