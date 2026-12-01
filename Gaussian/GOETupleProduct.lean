module

public import Gaussian.GOESortedChambers
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Concatenation of finite tuples transports product Lebesgue measures and densities. -/

@[expose] public section

noncomputable section

open Equiv MeasureTheory
open scoped ENNReal

namespace LevyProbe

/-- The coordinate equivalence joining two blocks at the positions specified by `e`. -/
def tupleMergeEquiv {m n r : ℕ} (e : Fin m ⊕ Fin n ≃ Fin r) :
    ((Fin m → ℝ) × (Fin n → ℝ)) ≃ᵐ (Fin r → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) e)

/-- A coordinate in the first block is preserved by the merge. -/
theorem tupleMergeEquiv_apply_inl {m n r : ℕ} (e : Fin m ⊕ Fin n ≃ Fin r)
    (p : (Fin m → ℝ) × (Fin n → ℝ)) (i : Fin m) : tupleMergeEquiv e p (e (.inl i)) = p.1 i := by
  simp only [tupleMergeEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-- A coordinate in the second block is preserved by the merge. -/
theorem tupleMergeEquiv_apply_inr {m n r : ℕ} (e : Fin m ⊕ Fin n ≃ Fin r)
    (p : (Fin m → ℝ) × (Fin n → ℝ)) (j : Fin n) : tupleMergeEquiv e p (e (.inr j)) = p.2 j := by
  simp only [tupleMergeEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-- Merging tuples into any fixed coordinate positions preserves product Lebesgue measure. -/
theorem measurePreserving_tupleMergeEquiv {m n r : ℕ} (e : Fin m ⊕ Fin n ≃ Fin r) :
    MeasurePreserving (tupleMergeEquiv e)
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin n → ℝ))) volume := by
  have h := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin m ⊕ Fin n => ℝ)
    (fun _ => (volume : Measure ℝ))
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin r => ℝ) e).comp h

/-- The consecutive two-block equivalence for tuples. -/
def tupleAppendEquiv (m n : ℕ) : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ᵐ (Fin (m+n) → ℝ) :=
  tupleMergeEquiv finSumFinEquiv

/-- Consecutive merging is ordinary concatenation. -/
theorem tupleAppendEquiv_apply {m n : ℕ} (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    tupleAppendEquiv m n p = Fin.append p.1 p.2 := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left, ← finSumFinEquiv_apply_left]
    exact tupleMergeEquiv_apply_inl finSumFinEquiv p j
  · intro j
    rw [Fin.append_right, ← finSumFinEquiv_apply_right]
    exact tupleMergeEquiv_apply_inr finSumFinEquiv p j

/-- Appending two finite tuples preserves product Lebesgue measure. -/
theorem measurePreserving_tupleAppendEquiv (m n : ℕ) :
    MeasurePreserving (tupleAppendEquiv m n)
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin n → ℝ))) volume :=
  measurePreserving_tupleMergeEquiv finSumFinEquiv

/-- Integrate product-weighted tests of the concatenated tuple by splitting the two coordinate blocks. -/
theorem lintegral_tupleAppend_mul {m n : ℕ} (G : (Fin (m+n) → ℝ) → ℝ≥0∞)
    (f : (Fin m → ℝ) → ℝ≥0∞) (g : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ p : (Fin m → ℝ) × (Fin n → ℝ), G (tupleAppendEquiv m n p) * (f p.1 * g p.2)
      ∂((volume : Measure (Fin m → ℝ)).prod volume)) =
      ∫⁻ x, G x * (f (x ∘ Fin.castAdd n) * g (x ∘ Fin.natAdd m)) := by
  let k (x : Fin (m+n) → ℝ) := G x * (f (x ∘ Fin.castAdd n) * g (x ∘ Fin.natAdd m))
  change _ = ∫⁻ x, k x
  rw [← (measurePreserving_tupleAppendEquiv m n).lintegral_comp_emb
    (tupleAppendEquiv m n).measurableEmbedding k]
  apply lintegral_congr
  intro p
  have h₁ : (tupleAppendEquiv m n p) ∘ Fin.castAdd n = p.1 := by
    funext i
    simp [tupleAppendEquiv_apply]
  have h₂ : (tupleAppendEquiv m n p) ∘ Fin.natAdd m = p.2 := by
    funext j
    simp [tupleAppendEquiv_apply]
  simp only [k, h₁, h₂]

/-- Appending samples from two weighted Lebesgue measures gives the product of the split densities. -/
theorem map_tupleAppendEquiv_prod_withDensity {m n : ℕ} {f : (Fin m → ℝ) → ℝ≥0∞}
    {g : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ((volume.withDensity f).prod (volume.withDensity g)).map (tupleAppendEquiv m n) =
      volume.withDensity (fun x => f (x ∘ Fin.castAdd n) * g (x ∘ Fin.natAdd m)) := by
  apply Measure.ext_of_lintegral
  intro H hH
  rw [MeasureTheory.lintegral_map hH (tupleAppendEquiv m n).measurable,
    prod_withDensity hf hg]
  have hfg : Measurable (fun p : (Fin m → ℝ) × (Fin n → ℝ) => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hF : Measurable (fun x : Fin (m+n) → ℝ => f (x ∘ Fin.castAdd n) * g (x ∘ Fin.natAdd m)) :=
    (hf.comp (Measurable.of_eval fun i => measurable_pi_apply _)).mul
      (hg.comp (Measurable.of_eval fun i => measurable_pi_apply _))
  have hHp : Measurable (fun p => H (tupleAppendEquiv m n p)) := hH.comp (tupleAppendEquiv m n).measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hfg hHp,
    lintegral_withDensity_eq_lintegral_mul _ hF hH]
  simpa only [Pi.mul_apply, mul_comm] using lintegral_tupleAppend_mul H f g

end LevyProbe
