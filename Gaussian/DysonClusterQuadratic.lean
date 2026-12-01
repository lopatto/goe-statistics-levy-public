module

public import Gaussian.DysonClusterRepulsion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The centered quadratic expansion of a cluster under finite position increments. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

def dysonClusterCenter (x : ι → ℝ) : ℝ := (∑ i, x i)/(Fintype.card ι:ℝ)

def dysonClusterRadiusSq (x : ι → ℝ) : ℝ := ∑ i, (x i-dysonClusterCenter x)^2

theorem dysonClusterCenter_add (x y : ι → ℝ) :
    dysonClusterCenter (x+y) = dysonClusterCenter x+dysonClusterCenter y := by
  simp only [dysonClusterCenter,Pi.add_apply,Finset.sum_add_distrib,add_div]

theorem dysonClusterCenter_smul (c : ℝ) (x : ι → ℝ) :
    dysonClusterCenter (fun i => c*x i) = c*dysonClusterCenter x := by
  rw [dysonClusterCenter, ← Finset.mul_sum, mul_div_assoc]
  rfl

theorem sum_sub_dysonClusterCenter [Nonempty ι] (x : ι → ℝ) :
    ∑ i, (x i-dysonClusterCenter x) = 0 := by
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,dysonClusterCenter]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),sub_self]

theorem dysonClusterRadiusSq_nonneg (x : ι → ℝ) : 0 ≤ dysonClusterRadiusSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dysonClusterRadiusSq_smul (c : ℝ) (x : ι → ℝ) :
    dysonClusterRadiusSq (fun i => c*x i) = c^2*dysonClusterRadiusSq x := by
  unfold dysonClusterRadiusSq
  rw [dysonClusterCenter_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The first-order increment of the cluster radius is the dot product of the
centered position vector with the raw increment vector. The quadratic part is
the radius squared of the increment vector itself. -/
theorem dysonClusterRadiusSq_add [Nonempty ι] (x y : ι → ℝ) :
    dysonClusterRadiusSq (x+y) = dysonClusterRadiusSq x +
      2*(∑ i, (x i-dysonClusterCenter x)*y i) + dysonClusterRadiusSq y := by
  have hTerm (i : ι) : (x i+y i-(dysonClusterCenter x+dysonClusterCenter y))^2 =
      (x i-dysonClusterCenter x)^2 +
      2*((x i-dysonClusterCenter x)*y i) + (y i-dysonClusterCenter y)^2 -
      2*(x i-dysonClusterCenter x)*dysonClusterCenter y := by ring
  have hZero := sum_sub_dysonClusterCenter x
  simp only [Finset.sum_sub_distrib] at hZero
  simp only [dysonClusterRadiusSq,Pi.add_apply,dysonClusterCenter_add,hTerm,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    hZero,mul_zero,zero_mul,sub_zero]

theorem dysonClusterRadiusSq_eq [Nonempty ι] (x : ι → ℝ) :
    dysonClusterRadiusSq x = (∑ i, (x i)^2) - (Fintype.card ι:ℝ)*(dysonClusterCenter x)^2 :=
  sum_sq_sub_clusterAverage x

end LevyProbe
