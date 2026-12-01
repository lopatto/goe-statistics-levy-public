module

public import Gaussian.DysonClusterQuadratic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Expanding radial noise into diagonal and off-diagonal covariance terms. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

theorem sq_sum_mul_sub_variance_eq_covariance_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a x : ι → ℝ) (v : ℝ) :
    (∑ i, a i*x i)^2 - v*(∑ i, (a i)^2) =
      ∑ i, ∑ j, a i*a j*(x i*x j-(if i=j then v else 0)) := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  have h₁ : (∑ i, a i*x i)^2 = ∑ i, ∑ j, a i*a j*(x i*x j) := by
    rw [pow_two,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ => by ring
  have h₂ : (∑ i, ∑ j, a i*a j*(if i=j then v else 0)) = v*(∑ i,(a i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring
  rw [h₁,h₂]

/-- Removing the common center removes one diagonal variance unit. -/
theorem dysonClusterRadiusSq_sub_variance_eq_covariance_sum {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → ℝ) (v : ℝ) :
    dysonClusterRadiusSq x - (Fintype.card ι-1:ℝ)*v =
      ∑ i, ∑ j, ((if i=j then (1:ℝ) else 0)-(Fintype.card ι:ℝ)⁻¹) *
        (x i*x j-(if i=j then v else 0)) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let C (i j : ι) := if i=j then (1:ℝ) else 0
  have hDiag (i : ι) : (∑ j, C i j*(x i*x j)) = (x i)^2 := by
    simp only [C,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,pow_two]
  have hDiagV (i : ι) : (∑ j,
      (C i j-n⁻¹)*(if i=j then v else 0)) = (1-n⁻¹)*v := by
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,C]
  have hSum : (∑ i, ∑ j, n⁻¹*(x i*x j)) =
      n⁻¹*(∑ i, x i)^2 := by rw [pow_two,Finset.sum_mul_sum]; simp only [Finset.mul_sum]
  have hMean : (∑ _i : ι, (1-n⁻¹)*v) = (n-1)*v := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change n*((1-n⁻¹)*v) = (n-1)*v
    field_simp [hn.ne']
  change dysonClusterRadiusSq x-(n-1)*v =
    ∑ i, ∑ j, (C i j-n⁻¹)*(x i*x j-(if i=j then v else 0))
  rw [dysonClusterRadiusSq_eq]
  unfold dysonClusterCenter
  change ((∑ i, (x i)^2)-n*((∑ i, x i)/n)^2)-(n-1)*v = _
  have hRow (i : ι) :
      (∑ j, (C i j-n⁻¹)*(x i*x j-(if i=j then v else 0))) =
        (x i)^2 - (∑ j, n⁻¹*(x i*x j)) - (1-n⁻¹)*v := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    have hFirst : (∑ j, (C i j-n⁻¹)*(x i*x j)) = (x i)^2 - (∑ j, n⁻¹*(x i*x j)) := by
      simp only [sub_mul,Finset.sum_sub_distrib,hDiag]
    rw [hFirst,hDiagV]
  simp only [hRow,Finset.sum_sub_distrib,hSum,hMean]
  field_simp [hn.ne']

end LevyProbe
