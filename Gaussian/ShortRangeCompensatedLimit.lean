module

public import Gaussian.ShortRangePrefixRepulsion
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Bounded ordered paths with antitone compensated prefixes have finite left limits. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace LevyProbe

/-- Each coordinate is the difference of two downward-prefix sums. Bounded
antitone compensated sums therefore give a common finite vector limit. -/
theorem exists_tendsto_shortRange_left_of_compensated_prefix
    {ι : Type*} [Fintype ι] [LinearOrder ι] {a τ R : ℝ} (ha : a < τ)
    (x W : ℝ → ι → ℝ) (hW : ContinuousAt W τ)
    (hPos : ∀ t ∈ Ioo a τ, ∀ i, |x t i-W t i| ≤ R)
    (hPrefix : ∀ S : Finset ι, (∀ i ∈ S, ∀ j, j ≤ i → j ∈ S) →
      AntitoneOn (fun t => ∑ i ∈ S, (x t i-W t i)) (Ioo a τ)) :
    ∃ L : ι → ℝ, Tendsto x (𝓝[<] τ) (𝓝 L) := by
  classical
  let D (S : Finset ι) (t : ℝ) : ℝ := ∑ i ∈ S, (x t i-W t i)
  let V (S : Finset ι) : ℝ := sInf (D S '' Ioo a τ)
  have hLim (S : Finset ι) (hS : ∀ i ∈ S, ∀ j, j ≤ i → j ∈ S) :
      Tendsto (D S) (𝓝[<] τ) (𝓝 (V S)) := by
    apply AntitoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr ha) (hPrefix S hS)
    refine ⟨-(S.card:ℝ)*R,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    change -(S.card:ℝ)*R ≤ ∑ i ∈ S, (x t i-W t i)
    calc
      _ = ∑ _i ∈ S, -R := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        (neg_le_neg (hPos t ht i)).trans (neg_abs_le _)
  let S (i : ι) := Finset.univ.filter (fun j => j ≤ i)
  let T (i : ι) := Finset.univ.filter (fun j => j < i)
  have hS (i j : ι) (hj : j ∈ S i) (l : ι) (hl : l ≤ j) : l ∈ S i := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
    exact hl.trans hj
  have hT (i j : ι) (hj : j ∈ T i) (l : ι) (hl : l ≤ j) : l ∈ T i := by
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
    exact hl.trans_lt hj
  have hEq (i : ι) : S i = insert i (T i) := by
    ext j
    simp [S,T,le_iff_lt_or_eq,or_comm]
  have hId (i : ι) (t : ℝ) : x t i = D (S i) t-D (T i) t+W t i := by
    unfold D
    rw [hEq,Finset.sum_insert (by simp [T])]
    ring
  let L (i : ι) := V (S i)-V (T i)+W τ i
  refine ⟨L,tendsto_pi_nhds.mpr fun i => ?_⟩
  have hFirst := hLim (S i) (hS i)
  have hSecond := hLim (T i) (hT i)
  have hW' : Tendsto (fun t => W t i) (𝓝[<] τ) (𝓝 (W τ i)) :=
    ((continuous_apply i).continuousAt.comp hW).continuousWithinAt
  have h := (hFirst.sub hSecond).add hW'
  exact h.congr (fun t => (hId i t).symm)

end LevyProbe
