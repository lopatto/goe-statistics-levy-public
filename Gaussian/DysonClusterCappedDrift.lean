module

public import Gaussian.DysonClusterExteriorForce
public import Gaussian.ShortRangeCappedWindowFamily
import Mathlib.Tactic.Ring

/-! Splitting the original capped masked drift into internal and exterior cluster forces. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- The ambient masked reciprocal sum restricted to the positive gap region
is exactly the internal subtype sum plus the separated exterior force. -/
theorem shortRangeCappedDrift_eq_cluster_split {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Finset κ) (C : κ → κ → ℝ) (x H : κ → ℝ) {N γ : ℝ} (hγ : 0 < γ)
    (hGap : ∀ i j, C i j ≠ 0 → γ ≤ |x i-x j|) (i : A) :
    N⁻¹*(∑ j, C i.1 j*shortRangeCappedReciprocal γ (x i.1-x j))+H i.1 =
      N⁻¹*(∑ j : A, C i.1 j.1/(x i.1-x j.1))+
        (N⁻¹*(∑ j ∈ Finset.univ \ A, C i.1 j/(x i.1-x j))+H i.1) := by
  let U (j : κ) := C i.1 j/(x i.1-x j)
  have hRec (j : κ) : C i.1 j*shortRangeCappedReciprocal γ (x i.1-x j) = U j := by
    by_cases hc : C i.1 j = 0
    · simp only [hc,zero_mul,U,zero_div]
    · rw [shortRangeCappedReciprocal_eq_inv hγ (hGap i.1 j hc)]
      exact (div_eq_mul_inv _ _).symm
  have hSum : (∑ j, U j) = (∑ j : A, U j)+(∑ j ∈ Finset.univ \ A, U j) := by
    rw [Finset.sum_coe_sort,add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ A)).symm
  simp only [hRec]
  rw [hSum]
  unfold U
  ring

/-- A finite neighbor mask is the same capped drift whether the sum is over
neighbors or over all labels with a zero-one coefficient. -/
theorem shortRangeCappedRepulsion_apply_eq_sum_mask {κ : Type*} [Fintype κ] [DecidableEq κ]
    (J : κ → Finset κ) (N γ : ℝ) (x : κ → ℝ) (i : κ) :
    shortRangeCappedRepulsion J N γ x i =
      N⁻¹*(∑ j, (if j ∈ J i then (1:ℝ) else 0)*shortRangeCappedReciprocal γ (x i-x j)) := by
  have hEq (j : κ) : (if j ∈ J i then (1:ℝ) else 0)*shortRangeCappedReciprocal γ (x i-x j) =
      if j ∈ J i then shortRangeCappedReciprocal γ (x i-x j) else 0 := by
    by_cases h : j ∈ J i <;> simp only [h,ite_true,ite_false,one_mul,zero_mul]
  simp_rw [hEq,← Finset.sum_filter]
  change N⁻¹*(∑ j ∈ J i, shortRangeCappedReciprocal γ (x i-x j)) = _
  have hFilter : Finset.univ.filter (fun j => j ∈ J i) = J i := by ext j; simp
  rw [hFilter]

end LevyProbe
