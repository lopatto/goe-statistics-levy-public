module

public import Mathlib.MeasureTheory.Measure.Real

/-! The first-failure bound for one column and the subsequent grid union. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The first failure in a vertical mesh column is either at its high starting
point or after a good preceding point. -/
theorem measureReal_bulkColumnFailure_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (bad : ℕ → Set Ω) (m : ℕ) {q budget : ℝ}
    (hq : 0 ≤ q) (hbudget : (m+1 : ℝ)*q ≤ budget)
    (hstart : μ.real (bad 0) ≤ q)
    (hstep : ∀ j < m, μ.real (bad j) ≤ budget →
      μ.real (bad (j+1) \ bad j) ≤ q) :
    μ.real (⋃ j ∈ Finset.range (m+1), bad j) ≤ (m+1 : ℝ)*q := by
  let U (k : ℕ) : Set Ω := ⋃ j ≤ k, bad j
  have hU (j k : ℕ) (hj : j ≤ k) : bad j ⊆ U k := by
    intro x hx
    exact mem_iUnion₂.2 ⟨j,hj,hx⟩
  have hZero : U 0 = bad 0 := by
    ext x
    simp [U]
  have hNext (j : ℕ) : U (j+1) = U j ∪ (bad (j+1) \ bad j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hx
      by_cases hkj : k ≤ j
      · exact Or.inl (hU k j hkj hx)
      · have he : k = j+1 := by omega
        subst k
        by_cases hbad : x ∈ bad j
        · exact Or.inl (hU j j le_rfl hbad)
        · exact Or.inr ⟨hx,hbad⟩
    · rintro (hx | hx)
      · obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hx
        exact hU k (j+1) (by omega) hx
      · exact hU (j+1) (j+1) le_rfl hx.1
  have hind (j : ℕ) (hj : j ≤ m) : μ.real (U j) ≤ (j+1 : ℝ)*q := by
    induction j with
    | zero => simpa [hZero] using hstart
    | succ j ih =>
        have hj' : j < m := by omega
        have hPrev := ih (by omega : j ≤ m)
        have hp : μ.real (bad j) ≤ budget :=
          ((measureReal_mono (hU j j le_rfl)).trans hPrev).trans
            ((mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+1 ≤ m+1 by omega)) hq).trans hbudget)
        rw [hNext]
        calc
          _ ≤ μ.real (U j)+μ.real (bad (j+1) \ bad j) := measureReal_union_le _ _
          _ ≤ (j+1 : ℝ)*q+q := add_le_add hPrev (hstep j hj' hp)
          _ = _ := by push_cast; ring
  have hEq : (⋃ j ∈ Finset.range (m+1), bad j) = U m := by
    ext x
    simp [U, Nat.lt_succ_iff]
  rw [hEq]
  exact hind m le_rfl

/-- Uniform column bounds give the two-dimensional grid failure estimate. -/
theorem measureReal_bulkGridFailure_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (bad : ι → ℕ → Set Ω) (m : ℕ) {q budget : ℝ}
    (hq : 0 ≤ q) (hbudget : (m+1 : ℝ)*q ≤ budget)
    (hstart : ∀ a, μ.real (bad a 0) ≤ q)
    (hstep : ∀ a j, j < m → μ.real (bad a j) ≤ budget →
      μ.real (bad a (j+1) \ bad a j) ≤ q) :
    μ.real (⋃ a, ⋃ j ∈ Finset.range (m+1), bad a j) ≤
      (Fintype.card ι : ℝ)*(m+1 : ℝ)*q := by
  classical
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _a : ι, (m+1 : ℝ)*q := Finset.sum_le_sum fun a _ =>
      measureReal_bulkColumnFailure_le (bad a) m hq hbudget (hstart a) (hstep a)
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

end LevyProbe
