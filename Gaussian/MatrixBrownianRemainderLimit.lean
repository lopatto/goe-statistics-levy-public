module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! An almost-sure vanishing Taylor remainder from an integrable quadratic budget. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace LevyProbe

/-- When nonnegative random budgets have uniformly bounded expectations, almost every sample
has a finite bound attained along arbitrarily late indices. The same applies after passing
to any deterministic subsequence. -/
theorem ae_exists_frequently_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : ℕ → Ω → ℝ} (hS : ∀ k, Integrable (S k) P) (hn : ∀ k ω, 0 ≤ S k ω) {C : ℝ}
    (hBound : ∀ k, (∫ ω, S k ω ∂P) ≤ C) :
    ∀ᵐ ω ∂P, ∃ M ≥ 0, ∃ᶠ k in atTop, S k ω ≤ M := by
  let X (k : ℕ) (ω : Ω) := ENNReal.ofReal (S k ω)
  let L (ω : Ω) := liminf (fun k => X k ω) atTop
  have hMeas (k : ℕ) : AEMeasurable (X k) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hS k).aemeasurable
  have hLm : AEMeasurable L P := by
    change AEMeasurable (fun ω => liminf (fun k => X k ω) atTop) P
    exact AEMeasurable.liminf hMeas
  have hL : (∫⁻ ω, L ω ∂P) ≤ ENNReal.ofReal C := by
    refine (lintegral_liminf_le' hMeas).trans (liminf_le_of_frequently_le' (.of_forall fun k => ?_))
    rw [show X k = fun ω => ENNReal.ofReal (S k ω) from rfl,
      ← ofReal_integral_eq_lintegral_ofReal (hS k) (ae_of_all _ (hn k))]
    exact ENNReal.ofReal_le_ofReal (hBound k)
  filter_upwards [ae_lt_top' hLm (hL.trans_lt ENNReal.ofReal_lt_top).ne] with ω hω
  let M := (L ω).toReal + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hLt : L ω < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hω.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hM).2 (lt_add_one _)
  refine ⟨M, hM.le, (frequently_lt_of_liminf_lt (by isBoundedDefault) hLt).mono fun k hk => ?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff hM.le).1 hk.le

/-- If a convergent remainder is eventually bounded by arbitrarily small multiples of a
frequently bounded nonnegative budget, its limit is zero. -/
theorem eq_zero_of_tendsto_of_eventually_abs_le_mul {R S : ℕ → ℝ} {x M : ℝ} (hM : 0 ≤ M)
    (hLim : Tendsto R atTop (𝓝 x)) (hSmall : ∀ ε > (0:ℝ), ∀ᶠ k in atTop, |R k| ≤ ε*S k)
    (hBound : ∃ᶠ k in atTop, S k ≤ M) : x = 0 := by
  by_contra hx
  let ε := |x| / (M+1)
  have hε : 0 < ε := div_pos (abs_pos.mpr hx) (by positivity)
  have hLe : |x| ≤ ε*M := le_of_tendsto_of_frequently hLim.abs <|
    (hBound.and_eventually (hSmall ε hε)).mono fun k hk =>
      hk.2.trans (mul_le_mul_of_nonneg_left hk.1 hε.le)
  have hlt : ε*M < |x| := calc
    _ < ε*(M+1) := mul_lt_mul_of_pos_left (lt_add_one _) hε
    _ = _ := div_mul_cancel₀ _ (by positivity)
  exact hlt.not_ge hLe

end LevyProbe
