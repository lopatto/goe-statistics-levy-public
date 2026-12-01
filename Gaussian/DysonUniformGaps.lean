module

public import Gaussian.DysonGapComparisonData
public import Gaussian.DysonSolutionPathSpace

/-! A collision-free reference path provides a uniform positive compact-window gap bound. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology
open scoped BigOperators

namespace LevyProbe

/-- A uniform lower bound on adjacent gaps gives the same lower bound for any pair of ranks. -/
theorem dysonAdjacentGap_le_abs_pair {n : ℕ} {x : Fin (n+1) → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hx : ∀ k, γ ≤ dysonAdjacentGap x k) {i j : Fin (n+1)} (hij : i ≠ j) :
    γ ≤ |x i-x j| := by
  have hMono : StrictMono x := Fin.strictMono_iff_lt_succ.2 fun k => sub_pos.1 (hγ.trans_le (hx k))
  have hPair (i j : Fin (n+1)) (hij : i < j) : γ ≤ x j-x i := by
    let k : Fin n := ⟨i.val, by have h : i.val < j.val := hij; omega⟩
    have hLeft : k.castSucc = i := Fin.ext rfl
    have hRight : k.succ ≤ j := hij
    have hGap := hx k
    unfold dysonAdjacentGap at hGap
    rw [hLeft] at hGap
    exact hGap.trans (sub_le_sub_right (hMono.monotone hRight) _)
  rcases lt_or_gt_of_ne hij with h | h
  · rw [abs_sub_comm,abs_of_pos (sub_pos.2 (hMono h))]
    exact hPair i j h
  · rw [abs_of_pos (sub_pos.2 (hMono h))]
    exact hPair j i h

/-- The drift is bounded uniformly in configurations whose adjacent gaps are at least `γ`. -/
theorem norm_dysonRepulsion_coordinate_le_of_adjacentGap {n : ℕ} {x : Fin (n+1) → ℝ}
    {γ : ℝ} (hγ : 0 < γ) (hx : ∀ k, γ ≤ dysonAdjacentGap x k) (i : Fin (n+1)) :
    ‖dysonRepulsion x i‖ ≤ γ⁻¹ := by
  have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hSum : ∑ j ∈ Finset.univ.erase i, |(x i-x j)⁻¹| ≤ ((n+1:ℕ):ℝ)*γ⁻¹ := calc
    _ ≤ ∑ _ ∈ Finset.univ.erase i, γ⁻¹ := by
      apply Finset.sum_le_sum
      intro j hj
      have h := dysonAdjacentGap_le_abs_pair hγ hx (Finset.ne_of_mem_erase hj).symm
      rw [abs_inv]
      exact (inv_le_inv₀ (hγ.trans_le h) hγ).2 h
    _ = ((Finset.univ.erase i).card:ℝ)*γ⁻¹ := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hγ.le)
      have hCard : (Finset.univ.erase i).card ≤ n+1 := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.erase i)
      exact_mod_cast hCard
  unfold dysonRepulsion
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (inv_nonneg.2 hn.le)]
  calc
    _ ≤ (((n+1:ℕ):ℝ)⁻¹)* (∑ j ∈ Finset.univ.erase i, |(x i-x j)⁻¹|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hn.le)
    _ ≤ (((n+1:ℕ):ℝ)⁻¹)*(((n+1:ℕ):ℝ)*γ⁻¹) :=
      mul_le_mul_of_nonneg_left hSum (inv_nonneg.2 hn.le)
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]

/-- Compactness gives a strictly positive common lower bound across all times and adjacent
ranks of any collision-free path. -/
theorem DysonPathOn.exists_pos_uniform_adjacentGap {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {B x : ℝ → Fin (n+1) → ℝ} (hX : DysonPathOn T B x) :
    ∃ γ > 0, ∀ t ∈ Icc 0 T, ∀ i, γ ≤ dysonAdjacentGap (x t) i := by
  let g (t : ℝ) (i : Fin n) := dysonAdjacentGap (x t) i
  have hPos (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin n) : 0 < g t i :=
    sub_pos.2 (hX.strictMono t ht (Fin.castSucc_lt_succ_iff.2 le_rfl))
  let f (t : ℝ) := ∑ i : Fin n, (g t i)⁻¹
  have hF : ContinuousOn f (Icc 0 T) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hC : ContinuousOn (fun t => g t i) (Icc 0 T) :=
      ((continuous_apply i.succ).comp_continuousOn hX.continuousOn).sub
        ((continuous_apply i.castSucc).comp_continuousOn hX.continuousOn)
    exact hC.inv₀ fun t ht => (hPos t ht i).ne'
  obtain ⟨u,hu,hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.2 hT⟩ hF
  have hNonneg : 0 ≤ f u := Finset.sum_nonneg fun i _ => inv_nonneg.2 (hPos u hu i).le
  refine ⟨(1+f u)⁻¹,inv_pos.2 (by linarith),?_⟩
  intro t ht i
  have hOne : (g t i)⁻¹ ≤ f t := Finset.single_le_sum
    (fun k _ => inv_nonneg.2 (hPos t ht k).le) (Finset.mem_univ i)
  have hf : f t ≤ f u := hMax ht
  have h := (inv_le_inv₀ (show 0 < 1+f u by linarith)
    (inv_pos.2 (hPos t ht i))).2 (show (g t i)⁻¹ ≤ 1+f u by linarith)
  rwa [inv_inv] at h

end LevyProbe
