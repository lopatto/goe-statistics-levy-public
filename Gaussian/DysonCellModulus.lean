module

public import Gaussian.DysonCellEnergyBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A polynomial cell modulus for the actual ordered Dyson path under continuous additive noise. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- Over a time cell the displacement is controlled by the additive
signal increment, regardless of how small the intervening gaps become. -/
theorem abs_dysonCoordinate_sub_le_of_bounded_cellSignal {n : ℕ} (hn : 0 < n)
    {s t A : ℝ} (hst : s ≤ t) (hA : 0 ≤ A) {x B : ℝ → Fin n → ℝ}
    (hX : ContinuousOn x (Icc s t)) (hB : ContinuousOn B (Icc s t))
    (hOrder : ∀ u ∈ Icc s t, StrictMono (x u))
    (hZero : B s = 0) (hSmall : ∀ u ∈ Icc s t, ∀ i, |B u i| ≤ A)
    (hDerivative : ∀ u ∈ Ioo s t, ∀ i,
      HasDerivAt (fun v => x v i-B v i) (dysonRepulsion (x u) i) u) (i : Fin n) :
    |x t i-x s i| ≤ Real.sqrt (4*(n : ℝ)^3*A^2+(n : ℝ)*(t-s))+(2*(n : ℝ)+1)*A := by
  let J := Icc s t
  let N : ℝ := n
  let c := fun i : Fin n => x s i+2*A*(i : ℝ)
  let y := fun (u : ℝ) (i : Fin n) => x u i-B u i-c i
  let E := fun u : ℝ => ∑ j, (y u j)^2
  have hSm : s ∈ J := ⟨le_rfl,hst⟩
  have hTm : t ∈ J := ⟨hst,le_rfl⟩
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hYS (j : Fin n) : y s j = -(2*A*(j : ℝ)) := by
    unfold y c
    rw [hZero,Pi.zero_apply]
    ring
  have hSort (u : ℝ) (hu : u ∈ J) : Monotone (fun j : Fin n => c j+B u j) := by
    intro j k hjk
    rcases eq_or_lt_of_le hjk with h | h
    · subst k
      exact le_rfl
    · have hRanks : (j : ℝ)+1 ≤ (k : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (show j.val < k.val from h)
      have hRankShift := mul_le_mul_of_nonneg_left hRanks (by positivity : 0 ≤ 2*A)
      have hB₁ := (abs_le.mp (hSmall u hu j)).2
      have hB₂ := (abs_le.mp (hSmall u hu k)).1
      have hStart := (hOrder s hSm).monotone hjk
      unfold c
      linarith only [hRankShift,hB₁,hB₂,hStart]
  have hY (j : Fin n) : ContinuousOn (fun u => y u j) J :=
    (((continuous_apply j).comp_continuousOn hX).sub
      ((continuous_apply j).comp_continuousOn hB)).sub continuousOn_const
  have hCont : ContinuousOn E J := continuousOn_finsetSum _ (fun j _ => (hY j).pow 2)
  have hD (u : ℝ) (hu : u ∈ Ioo s t) :
      HasDerivAt E (∑ j, 2*y u j*dysonRepulsion (x u) j) u := by
    apply HasDerivAt.fun_sum
    intro j _
    have h : HasDerivAt (fun v => y v j) (dysonRepulsion (x u) j) u :=
      (hDerivative u hu j).sub_const (c j)
    have hProd := h.fun_mul h
    have hCoeff : dysonRepulsion (x u) j*y u j+y u j*dysonRepulsion (x u) j =
        2*y u j*dysonRepulsion (x u) j := by ring
    rw [hCoeff] at hProd
    simpa only [pow_two] using hProd
  have hRate (u : ℝ) (hu : u ∈ Ioo s t) : deriv E u ≤ N := by
    rw [(hD u hu).deriv]
    convert sum_two_sub_mul_dysonRepulsion_le hn (hOrder u (Ioo_subset_Icc_self hu))
      (hSort u (Ioo_subset_Icc_self hu)) using 1
    apply Finset.sum_congr rfl
    intro j _
    unfold y
    ring
  have hT : E t-E s ≤ N*(t-s) := by
    apply (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le hCont ?_ ?_ s hSm t hTm hst
    · rw [interior_Icc]
      exact fun u hu => (hD u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact hRate
  have hIdx (j : Fin n) : (j : ℝ) ≤ N := by
    change (j.val : ℝ) ≤ (n : ℝ)
    exact_mod_cast j.isLt.le
  have hE₀ : E s ≤ 4*N^3*A^2 := by
    unfold E
    calc
      _ ≤ ∑ _j : Fin n, (2*A*N)^2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [hYS,neg_sq]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hIdx j) (by positivity)) 2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have hCoord : (y t i)^2 ≤ E t := Finset.single_le_sum
    (f := fun j => (y t j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hSq : (y t i)^2 ≤ 4*N^3*A^2+N*(t-s) := by linarith only [hCoord,hE₀,hT]
  have hYbound : |y t i| ≤ Real.sqrt (4*N^3*A^2+N*(t-s)) := by
    have hd := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_sq_eq_abs] at hd
  have hDelta : x t i-x s i = y t i+B t i+2*A*(i : ℝ) := by unfold y c; ring
  rw [hDelta]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*A*(i : ℝ))]
  exact (add_le_add (add_le_add hYbound (hSmall t hTm i))
    (mul_le_mul_of_nonneg_left (hIdx i) (by positivity))).trans_eq (by ring)

end LevyProbe
