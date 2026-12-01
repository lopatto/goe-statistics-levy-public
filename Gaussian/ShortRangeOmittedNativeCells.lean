module

public import Gaussian.ShortRangeOmittedNativeCorridor

/-! Exact cumulative and matching-cell identities on the native rank interval. -/

@[expose] public section

set_option autoImplicit false

open Set MeasureTheory

namespace LevyProbe

/-- The native cumulative level (i+p)/N agrees with the integer-rank
form p/N+i/N on the entire matching interval. -/
theorem shortRange_integerGrid_cumulative {n : ℕ} (hn : 0 < n)
    (γ : Fin n → ℝ) (μ : Measure ℝ) (a b : Fin n) (p : ℝ)
    (hCDF : ∀ i : Fin n, a ≤ i → i ≤ b →
      μ.real (Iic (γ i)) = ((i.val:ℝ)+p)/(n:ℝ)) :
    ∀ j ∈ Icc (a.val:ℤ) (b.val:ℤ),
      μ.real (Iic (shortRangeIntegerClassicalGrid hn γ j)) = p/(n:ℝ)+(j:ℝ)/(n:ℝ) := by
  intro j hj
  obtain ⟨hja,hjb⟩ := hj
  have hj₀ : 0 ≤ j := (Int.natCast_nonneg a.val).trans hja
  let i : Fin n := ⟨j.toNat,by have := b.isLt; omega⟩
  have hi : (i.val:ℤ) = j := Int.toNat_of_nonneg hj₀
  have hai : a ≤ i := by change a.val ≤ i.val; omega
  have hib : i ≤ b := by change i.val ≤ b.val; omega
  rw [← hi,shortRangeIntegerClassicalGrid_apply,hCDF i hai hib,Int.cast_natCast,add_div,add_comm]


/-- Each retained cell uses the actual full rank and predecessor. Its
position error and cell width inherit the full bulk bounds. -/
theorem shortRange_omitted_matchingCell_bounds {n : ℕ} (hn : 0 < n)
    (v γ : Fin n → ℝ) (a b : Fin n) {err width : ℝ}
    (hRigid : ∀ i : Fin n, a ≤ i → i ≤ b → |v i-γ i| ≤ err)
    (hSpacing : ∀ i j : Fin n, a ≤ i → i ≤ b → a ≤ j → j ≤ b →
      |γ i-γ j| ≤ width*(Nat.dist i.val j.val:ℝ)) :
    let γ' := shortRangeIntegerClassicalGrid hn γ
    let Q : Finset (Fin n) := Finset.univ.filter (fun j =>
      (a.val:ℤ) < (j.val:ℤ) ∧ (j.val:ℤ) ≤ (b.val:ℤ))
    ∀ j ∈ Q, |v j-γ' (j.val:ℤ)| ≤ err ∧ γ' (j.val:ℤ)-γ' ((j.val:ℤ)-1) ≤ width := by
  intro γ' Q j hj
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hj).2
  have haj : a.val < j.val := by exact_mod_cast ha
  have hjb : j.val ≤ b.val := by exact_mod_cast hb
  let prev : Fin n := ⟨j.val-1,(Nat.sub_le _ _).trans_lt j.isLt⟩
  have hprev : (j.val:ℤ)-1 = (prev.val:ℤ) := by
    dsimp only [prev]
    omega
  have hap : a ≤ prev := by change a.val ≤ j.val-1; omega
  have hpb : prev ≤ b := by change j.val-1 ≤ b.val; omega
  have hLe : prev.val ≤ j.val := Nat.sub_le _ _
  have hDist : Nat.dist j.val prev.val = 1 := by
    rw [Nat.dist_eq_sub_of_le_right hLe]
    dsimp only [prev]
    omega
  change |v j-shortRangeIntegerClassicalGrid hn γ (j.val:ℤ)| ≤ err ∧
    shortRangeIntegerClassicalGrid hn γ (j.val:ℤ)-shortRangeIntegerClassicalGrid hn γ ((j.val:ℤ)-1) ≤ width
  rw [hprev,shortRangeIntegerClassicalGrid_apply,shortRangeIntegerClassicalGrid_apply]
  have hAbs := hSpacing j prev haj.le hjb hap hpb
  rw [hDist,Nat.cast_one,mul_one] at hAbs
  exact ⟨hRigid j haj.le hjb,(le_abs_self _).trans hAbs⟩

end LevyProbe
