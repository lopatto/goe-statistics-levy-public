module

public import Gaussian.LSYClassicalGridPowers
import Mathlib.Data.Finset.Max

/-! A symmetric real rank window is an exact finite interval of labels. -/

@[expose] public section

open Set

namespace LevyProbe

/-- The finite labels within a prescribed real distance of a given
label form one closed order interval containing that label. -/
theorem exists_fin_Icc_eq_abs_rank_window {n : ℕ} (i₀ : Fin n) {W : ℝ} (hW : 0 ≤ W) :
    ∃ lo hi : Fin n, lo ≤ i₀ ∧ i₀ ≤ hi ∧ ∀ i : Fin n,
      i ∈ Icc lo hi ↔ |(i : ℝ)-(i₀ : ℝ)| ≤ W := by
  classical
  let s := Finset.univ.filter (fun i : Fin n => |(i : ℝ)-(i₀ : ℝ)| ≤ W)
  have hMid : i₀ ∈ s := by simpa only [s,Finset.mem_filter,Finset.mem_univ,true_and,sub_self,abs_zero]
  have hS : s.Nonempty := ⟨i₀,hMid⟩
  let lo := s.min' hS
  let hi := s.max' hS
  have hLo := (Finset.mem_filter.mp (s.min'_mem hS)).2
  have hHi := (Finset.mem_filter.mp (s.max'_mem hS)).2
  refine ⟨lo,hi,s.min'_le _ hMid,s.le_max' _ hMid,?_⟩
  intro i
  constructor
  · intro hi'
    have h₁ : (lo : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi'.1
    have h₂ : (i : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hi'.2
    refine abs_le.mpr ⟨?_,?_⟩
    · exact ((abs_le.mp hLo).1).trans (sub_le_sub_right h₁ _)
    · exact (sub_le_sub_right h₂ _).trans ((abs_le.mp hHi).2)
  · intro h
    have hIn : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩
    exact ⟨s.min'_le i hIn,s.le_max' i hIn⟩

end LevyProbe
