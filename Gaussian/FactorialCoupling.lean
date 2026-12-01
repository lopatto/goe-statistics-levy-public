module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions

/-! A microscopic coupling estimate for ordered distinct factorial tests. -/

@[expose] public section

noncomputable section

open Function Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- A compact smooth test has a fixed bounding box, a uniform bound and a
global Lipschitz constant before any matrix size or eigenvalue law is chosen. -/
theorem exists_compactSmoothFactorialTest_bounds {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : (Fin k → ℝ) → E}
    (hSmooth : ContDiff ℝ 1 F) (hCompact : HasCompactSupport F) :
    ∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧ ∃ K : ℝ≥0,
      (∀ v, ‖F v‖ ≤ B) ∧ (∀ v i, R < |v i| → F v = 0) ∧ LipschitzWith K F := by
  have hCompact' : IsCompact (tsupport F) := hCompact
  obtain ⟨R, hR, hSupport⟩ := hCompact'.isBounded.exists_pos_norm_le
  obtain ⟨B, hB⟩ := hCompact.exists_bound_of_continuous hSmooth.continuous
  have hGradCompact := hCompact.fderiv ℝ
  obtain ⟨L, hL⟩ := hGradCompact.exists_bound_of_continuous (hSmooth.continuous_fderiv (by decide))
  let K : ℝ≥0 := ⟨L, (norm_nonneg _).trans (hL 0)⟩
  refine ⟨R, B, hR, (norm_nonneg _).trans (hB 0), K, hB, ?_, ?_⟩
  · intro v i hi
    by_contra h
    have hv : v ∈ tsupport F := subset_tsupport F h
    have hCoord : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
    exact (not_le_of_gt hi) (hCoord.trans (hSupport v hv))
  · apply lipschitzWith_of_nnNorm_fderiv_le (hSmooth.differentiable (by decide))
    intro v
    exact NNReal.coe_le_coe.mp (hL v)

private theorem card_factorialTuples_in_sites_le {n k : ℕ} (sites : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin k ↪ Fin n)).filter (fun ρ => ∀ i, ρ i ∈ sites)).card ≤ sites.card^k := by
  let J := (Finset.univ : Finset (Fin k ↪ Fin n)).filter (fun ρ => ∀ i, ρ i ∈ sites)
  let f (ρ : J) (i : Fin k) : sites := ⟨ρ.1 i, (Finset.mem_filter.mp ρ.2).2 i⟩
  have hf : Function.Injective f := by
    intro ρ σ h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact congrArg Subtype.val (congrFun h i)
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using h

/-- A uniform test bound controls the full factorial sum by `n^k` times
that bound, with no localization hypothesis. -/
theorem norm_orderedFactorialSum_le_of_bound {n k : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : (Fin k → ℝ) → E} {B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) (x : Fin n → ℝ) :
    ‖∑ ρ : Fin k ↪ Fin n, F (fun i => x (ρ i))‖ ≤ (n : ℝ)^k*B := by
  have hCard := Fintype.card_le_of_injective (fun ρ : Fin k ↪ Fin n => (ρ : Fin k → Fin n))
    Function.Embedding.coe_injective
  have hCount : (Fintype.card (Fin k ↪ Fin n) : ℝ) ≤ (n : ℝ)^k := by
    exact_mod_cast (show Fintype.card (Fin k ↪ Fin n) ≤ n^k by simpa using hCard)
  calc
    _ ≤ ∑ ρ : Fin k ↪ Fin n, ‖F (fun i => x (ρ i))‖ := norm_sum_le ..
    _ ≤ ∑ _ρ : Fin k ↪ Fin n, B := Finset.sum_le_sum fun _ _ => hB _
    _ = (Fintype.card (Fin k ↪ Fin n) : ℝ)*B := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCount ((norm_nonneg _).trans (hB 0))

/-- `universalityperturbation2`: a microscopic coupling of the active labels
transfers to the ordered distinct factorial observation. Labels outside
the band do not contribute to either sum because of the test support. -/
theorem norm_orderedFactorialSum_sub_le_of_local_coupling {n k : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : (Fin k → ℝ) → E} {K : ℝ≥0} (hLip : LipschitzWith K F) {R e : ℝ} (he : 0 ≤ e)
    (hSupport : ∀ v i, R < |v i| → F v = 0) (sites : Finset (Fin n)) (x y : Fin n → ℝ)
    (hOutside : ∀ j ∉ sites, R < |x j| ∧ R < |y j|) (hClose : ∀ j ∈ sites, |x j-y j| ≤ e) :
    ‖(∑ ρ : Fin k ↪ Fin n, F (fun i => x (ρ i)))-(∑ ρ : Fin k ↪ Fin n, F (fun i => y (ρ i)))‖ ≤
      (sites.card : ℝ)^k*((K : ℝ)*e) := by
  classical
  let J := (Finset.univ : Finset (Fin k ↪ Fin n)).filter (fun ρ => ∀ i, ρ i ∈ sites)
  have hRestrict (z : Fin n → ℝ) (hz : ∀ j ∉ sites, R < |z j|) :
      (∑ ρ : Fin k ↪ Fin n, F (fun i => z (ρ i))) = ∑ ρ ∈ J, F (fun i => z (ρ i)) := by
    refine (Finset.sum_subset (Finset.subset_univ J) ?_).symm
    intro ρ _ hρ
    have hNot : ¬∀ i, ρ i ∈ sites := by simpa only [J, Finset.mem_filter, Finset.mem_univ, true_and] using hρ
    obtain ⟨i, hi⟩ := not_forall.mp hNot
    exact hSupport _ i (hz _ hi)
  have hPoint (ρ : Fin k ↪ Fin n) (hρ : ρ ∈ J) :
      ‖F (fun i => x (ρ i))-F (fun i => y (ρ i))‖ ≤ (K : ℝ)*e := by
    have hLabels := (Finset.mem_filter.mp hρ).2
    have hTuple : ‖(fun i => x (ρ i))-(fun i => y (ρ i))‖ ≤ e :=
      (pi_norm_le_iff_of_nonneg he).mpr (fun i => by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using hClose (ρ i) (hLabels i))
    have h := hLip.dist_le_mul (fun i => x (ρ i)) (fun i => y (ρ i))
    simp only [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hTuple K.coe_nonneg)
  have hCard : (J.card : ℝ) ≤ (sites.card : ℝ)^k := by
    exact_mod_cast card_factorialTuples_in_sites_le (k := k) sites
  rw [hRestrict x (fun j hj => (hOutside j hj).1), hRestrict y (fun j hj => (hOutside j hj).2),
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ ρ ∈ J, ‖F (fun i => x (ρ i))-F (fun i => y (ρ i))‖ := norm_sum_le ..
    _ ≤ ∑ _ρ ∈ J, (K : ℝ)*e := Finset.sum_le_sum hPoint
    _ = (J.card : ℝ)*((K : ℝ)*e) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (mul_nonneg K.coe_nonneg he)

end LevyProbe
