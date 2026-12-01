module

public import Gaussian.GOEConditioning
public import Gaussian.GOEInterlacing
import Mathlib.Data.Fintype.CardEmbedding

/-! Unfolded counts and comparison with compact factorial tests. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `gapscorrelations`: a count in the symmetric unfolded interval of radius `R`. -/
def unfoldedEigenvalueCount {n : ℕ} (x : UpperEntries n) (R : ℝ) : ℕ :=
  spectralCount x (-R / ((n : ℝ) * semicircleDensity 0)) (R / ((n : ℝ) * semicircleDensity 0))

theorem semicircleDensity_zero_pos : 0 < semicircleDensity 0 := by
  rw [semicircleDensity_zero]
  exact one_div_pos.mpr Real.pi_pos

/-- `universalityperturbation3`: each unfolded window count is Borel measurable. -/
theorem measurable_unfoldedEigenvalueCount {n : ℕ} (R : ℝ) :
    Measurable (fun x : UpperEntries n => unfoldedEigenvalueCount x R) :=
  measurable_spectralCount _ _

/-- `universalityperturbation3`: the count is monotone in its unfolded radius. -/
theorem unfoldedEigenvalueCount_mono {n : ℕ} (x : UpperEntries n) {R S : ℝ} (h : R ≤ S) :
    unfoldedEigenvalueCount x R ≤ unfoldedEigenvalueCount x S := by
  have hden : 0 ≤ (n : ℝ) * semicircleDensity 0 :=
    mul_nonneg (Nat.cast_nonneg n) semicircleDensity_zero_pos.le
  exact spectralCount_mono x (div_le_div_of_nonneg_right (neg_le_neg h) hden)
    (div_le_div_of_nonneg_right h hden)

/-- `universalityperturbation3`: a finite GOE interval count is bounded by its dimension. -/
theorem unfoldedEigenvalueCount_le {n : ℕ} (x : UpperEntries n) (R : ℝ) :
    unfoldedEigenvalueCount x R ≤ n := by
  classical
  unfold unfoldedEigenvalueCount spectralCount
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- `universalityperturbation3`: a rescaled one-row smaller compression has at most one
more eigenvalue than the full matrix in a window with twice the unfolded radius. -/
theorem unfoldedEigenvalueCount_rescaledPrincipal_le {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R)
    (f : Fin n ↪o Fin (n + 1)) (x : UpperEntries (n + 1)) :
    unfoldedEigenvalueCount (Real.sqrt (((n + 1 : ℕ) : ℝ) / n) • principalUpperEntries f x) R ≤
      unfoldedEigenvalueCount x (2 * R) + 1 := by
  let ρ := semicircleDensity 0
  have hρ : 0 < ρ := semicircleDensity_zero_pos
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let c := Real.sqrt (((n + 1 : ℕ) : ℝ) / n)
  have harg : 0 < ((n + 1 : ℕ) : ℝ) / n := by positivity
  have hc : 0 < c := Real.sqrt_pos.mpr harg
  have hc₂ : c ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, (le_trans ?_ (show (2 : ℝ) ≤ 2 ^ 2 by norm_num))⟩
    apply (div_le_iff₀ hn₀).2
    push_cast
    linarith
  have hscale : c ^ 2 * ((n : ℝ) * ρ) = ((n + 1 : ℕ) : ℝ) * ρ := by
    rw [show c ^ 2 = ((n + 1 : ℕ) : ℝ) / n from Real.sq_sqrt harg.le]
    field_simp
  have hr (t : ℝ) : t / ((n : ℝ) * ρ) / c = c * t / (((n + 1 : ℕ) : ℝ) * ρ) := by
    rw [← hscale]
    field_simp [hc.ne', hn₀.ne', hρ.ne']
  change spectralCount (c • principalUpperEntries f x) (-R / ((n : ℝ) * ρ)) (R / ((n : ℝ) * ρ)) ≤
    spectralCount x (-(2 * R) / (((n + 1 : ℕ) : ℝ) * ρ)) (2 * R / (((n + 1 : ℕ) : ℝ) * ρ)) + 1
  rw [spectralCount_smul hc, hr, hr]
  have hbig : c * R ≤ 2 * R := mul_le_mul_of_nonneg_right hc₂ hR
  have hbig' : -(2 * R) ≤ c * (-R) := by linarith
  have hden : 0 ≤ ((n + 1 : ℕ) : ℝ) * ρ := by positivity
  exact (spectralCount_mono _ (div_le_div_of_nonneg_right hbig' hden)
    (div_le_div_of_nonneg_right hbig hden)).trans (spectralCount_principal_le_add_one f x _ _)

private def unfoldedIndices {n : ℕ} (x : UpperEntries n) (R : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => eigenvalue x i ∈
    Icc (-R / ((n : ℝ) * semicircleDensity 0)) (R / ((n : ℝ) * semicircleDensity 0)))

private theorem mem_unfoldedIndices {n : ℕ} (hn : 0 < n) (x : UpperEntries n) (R : ℝ) (i : Fin n) :
    i ∈ unfoldedIndices x R ↔ |(n : ℝ) * semicircleDensity 0 * eigenvalue x i| ≤ R := by
  have hscale : 0 < (n : ℝ) * semicircleDensity 0 :=
    mul_pos (Nat.cast_pos.mpr hn) semicircleDensity_zero_pos
  simp only [unfoldedIndices, Finset.mem_filter, Finset.mem_univ, true_and, mem_Icc, abs_le]
  rw [div_le_iff₀ hscale, le_div_iff₀ hscale, mul_comm (eigenvalue x i)]

private theorem card_unfoldedIndices {n : ℕ} (x : UpperEntries n) (R : ℝ) :
    (unfoldedIndices x R).card = unfoldedEigenvalueCount x R :=
  (spectralCount_eq_card_eigenvalue _ _ _).symm

private def unfoldedTupleEmb {n k : ℕ} (s : Finset (Fin n)) :
    (Fin k ↪ (↥s)) ↪ (Fin k ↪ Fin n) where
  toFun ι := ι.trans (Function.Embedding.subtype _)
  inj' := by
    intro ι κ h
    ext i
    exact congrArg (fun e : Fin k ↪ Fin n => (e i).val) h

private theorem mem_map_unfoldedTupleEmb {n k : ℕ} {s : Finset (Fin n)} {ι : Fin k ↪ Fin n} :
    ι ∈ Finset.univ.map (unfoldedTupleEmb s) ↔ ∀ i, ι i ∈ s := by
  classical
  constructor
  · intro h i
    obtain ⟨κ, _, rfl⟩ := Finset.mem_map.mp h
    exact (κ i).2
  · intro h
    refine Finset.mem_map.mpr ⟨ι.codRestrict s h, Finset.mem_univ _, ?_⟩
    ext i
    rfl

private theorem card_map_unfoldedTupleEmb {n k : ℕ} (s : Finset (Fin n)) :
    (Finset.univ.map (unfoldedTupleEmb (k := k) s)).card = s.card.descFactorial k := by
  classical
  rw [Finset.card_map, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
  simp

private theorem norm_unfoldedTuple_le_iff {n k : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R)
    (x : UpperEntries n) (ι : Fin k ↪ Fin n) :
    ‖(fun i => (n : ℝ) * semicircleDensity 0 * eigenvalue x (ι i) : Fin k → ℝ)‖ ≤ R ↔
      ι ∈ Finset.univ.map (unfoldedTupleEmb (unfoldedIndices x R)) := by
  classical
  rw [pi_norm_le_iff_of_nonneg hR, mem_map_unfoldedTupleEmb]
  simp only [mem_unfoldedIndices hn, Real.norm_eq_abs]

/-- `universalityperturbation3`: a bounded factorial test supported inside the radius `R`
is bounded pointwise by the `k`th power of the unfolded count. -/
theorem norm_factorialSum_le_unfoldedEigenvalueCount {n k : ℕ} (hn : 0 < n) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {F : (Fin k → ℝ) → ℝ} (hF : ∀ a, ‖F a‖ ≤ M)
    (hsupp : ∀ a, R < ‖a‖ → F a = 0) (x : UpperEntries n) :
    ‖factorialSum 0 (semicircleDensity 0) F x‖ ≤ (unfoldedEigenvalueCount x R : ℝ) ^ k * M := by
  classical
  let t (ι : Fin k ↪ Fin n) := fun i => (n : ℝ) * semicircleDensity 0 * eigenvalue x (ι i)
  let s : Finset (Fin k ↪ Fin n) := Finset.univ.map (unfoldedTupleEmb (unfoldedIndices x R))
  have hcard : s.card = (unfoldedEigenvalueCount x R).descFactorial k :=
    (card_map_unfoldedTupleEmb _).trans (by rw [card_unfoldedIndices])
  have hzero (ι : Fin k ↪ Fin n) (hi : ι ∉ s) : F (t ι) = 0 :=
    hsupp _ (lt_of_not_ge fun h => hi ((norm_unfoldedTuple_le_iff hn hR x ι).mp h))
  unfold factorialSum
  simp only [sub_zero]
  calc
    ‖∑ ι, F (t ι)‖ ≤ ∑ ι, ‖F (t ι)‖ := norm_sum_le _ _
    _ = ∑ ι ∈ s, ‖F (t ι)‖ := (Finset.sum_subset (Finset.subset_univ s) (by
      intro ι _ hi
      rw [hzero ι hi, norm_zero])).symm
    _ ≤ ∑ _ι ∈ s, M := Finset.sum_le_sum (fun _ _ => hF _)
    _ = (s.card : ℝ) * M := by simp
    _ ≤ (unfoldedEigenvalueCount x R : ℝ) ^ k * M := mul_le_mul_of_nonneg_right
      (by rw [hcard]; exact_mod_cast Nat.descFactorial_le_pow _ _) hM

/-- `universalityperturbation3`: a nonnegative test equal to one on the radius `R`
dominates the falling factorial of the unfolded count. -/
theorem descFactorial_unfoldedEigenvalueCount_le_factorialSum {n k : ℕ} (hn : 0 < n) {R : ℝ}
    (hR : 0 ≤ R) {H : (Fin k → ℝ) → ℝ} (hH₀ : ∀ a, 0 ≤ H a)
    (hH₁ : ∀ a, ‖a‖ ≤ R → H a = 1) (x : UpperEntries n) :
    ((unfoldedEigenvalueCount x R).descFactorial k : ℝ) ≤ factorialSum 0 (semicircleDensity 0) H x := by
  classical
  let t (ι : Fin k ↪ Fin n) := fun i => (n : ℝ) * semicircleDensity 0 * eigenvalue x (ι i)
  let s : Finset (Fin k ↪ Fin n) := Finset.univ.map (unfoldedTupleEmb (unfoldedIndices x R))
  have hcard : s.card = (unfoldedEigenvalueCount x R).descFactorial k :=
    (card_map_unfoldedTupleEmb _).trans (by rw [card_unfoldedIndices])
  unfold factorialSum
  simp only [sub_zero]
  calc
    ((unfoldedEigenvalueCount x R).descFactorial k : ℝ) = ∑ _ι ∈ s, (1 : ℝ) := by simp [hcard]
    _ = ∑ ι ∈ s, H (t ι) := Finset.sum_congr rfl (fun ι hi =>
      (hH₁ _ ((norm_unfoldedTuple_le_iff hn hR x ι).mpr hi)).symm)
    _ ≤ ∑ ι, H (t ι) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun _ _ _ => hH₀ _)

end LevyProbe
