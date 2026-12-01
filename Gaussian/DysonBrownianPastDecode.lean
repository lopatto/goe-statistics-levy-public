module

public import Gaussian.DysonSolutionPrefix

/-! A measurable recovery of a compact continuous path from the raw Brownian history. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal

namespace LevyProbe

/-- Any recovered compact prefix is determined by its countable dense
evaluations, and the inverse is measurable on the whole raw history space. -/
theorem exists_decode_brownianVectorPast {n : ℕ} (s : ℝ≥0) (σ : ℝ) :
    ∃ F : (Fin n → Iic s → ℝ) → DysonWindowPath n s, Measurable F ∧
      ∀ (x : DysonWindowPath n s) (w : Fin n → Iic s → ℝ),
        (∀ t : Icc (0:ℝ) (s:ℝ), ∀ i,
          x t i = σ*w i ⟨t.val.toNNReal, by
            exact_mod_cast (show (t.val.toNNReal:ℝ) ≤ (s:ℝ) from
              (Real.coe_toNNReal _ t.property.1).trans_le t.property.2)⟩) →
        F w = x := by
  let J := Icc (0:ℝ) (s:ℝ)
  obtain ⟨D,hCount,hDense⟩ := TopologicalSpace.exists_countable_dense J
  let _ : Countable D := hCount
  let enc (X : DysonWindowPath n s) (d : D) := X d.val
  have hEnc : Continuous enc := continuous_pi fun d => continuous_eval_const d.val
  have hInj : Function.Injective enc := by
    intro X Y hEq
    exact ContinuousMap.ext (congr_fun (Continuous.ext_on hDense X.continuous Y.continuous
      fun t ht => congr_fun hEq (⟨t,ht⟩ : D)))
  obtain ⟨dec,hDec,hId⟩ := (hEnc.measurableEmbedding hInj).exists_measurable_extend
    (measurable_id : Measurable (id : DysonWindowPath n s → DysonWindowPath n s)) (fun _ => ⟨0⟩)
  let time (d : D) : Iic s := ⟨d.val.val.toNNReal,by
    exact_mod_cast (show (d.val.val.toNNReal:ℝ) ≤ s from
      (Real.coe_toNNReal _ d.val.property.1).trans_le d.val.property.2)⟩
  let read (w : Fin n → Iic s → ℝ) (d : D) (i : Fin n) := σ*w i (time d)
  have hRead : Measurable read := by unfold read; fun_prop
  refine ⟨dec ∘ read,hDec.comp hRead,?_⟩
  intro X w hX
  have h : read w = enc X := by
    funext d i
    exact (hX d.val i).symm
  exact (congrArg dec h).trans (congrFun hId X)

end LevyProbe
