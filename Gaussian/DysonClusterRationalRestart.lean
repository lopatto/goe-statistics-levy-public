module

public import Gaussian.DysonCollisionClusters
public import Gaussian.DysonClusterContinuity
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The final interval of an equal-position group can start at a rational date. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace LevyProbe

/-- A property holding near a finite time from the left holds on a whole
final interval starting at some rational date strictly above a given bound. -/
theorem exists_rat_Ico_of_eventually_nhdsLT {p : ℝ → Prop} {a σ : ℝ} (ha : a < σ)
    (hp : ∀ᶠ t in 𝓝[<] σ, p t) :
    ∃ q : ℚ, a < (q:ℝ) ∧ (q:ℝ) < σ ∧ ∀ t ∈ Ico (q:ℝ) σ, p t := by
  obtain ⟨U,hU,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hU
  have h := max_lt ha (sub_lt_self σ hε)
  obtain ⟨q,hq,hqσ⟩ := exists_rat_btwn h
  refine ⟨q,(le_max_left a (σ-ε)).trans_lt hq,hqσ,?_⟩
  intro t ht
  apply hSub
  refine ⟨hBall ?_,ht.2⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
  have h := ((le_max_right a (σ-ε)).trans_lt hq).trans_le ht.1
  linarith only [h]

theorem dysonClusterRadiusSq_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    dysonClusterRadiusSq (fun _ : ι => c) = 0 := by
  have hc : dysonClusterCenter (fun _ : ι => c) = c := by
    unfold dysonClusterCenter
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  simp only [dysonClusterRadiusSq,hc,sub_self,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]

theorem dysonClusterRadiusSq_pos_of_not_constant {ι : Type*} [Fintype ι]
    {x : ι → ℝ} {i j : ι} (h : x i ≠ x j) : 0 < dysonClusterRadiusSq x := by
  by_contra! hn
  have hzero := le_antisymm hn (dysonClusterRadiusSq_nonneg x)
  have he0 (a : ι) : x a-dysonClusterCenter x = 0 := by
    have hle : (x a-dysonClusterCenter x)^2 ≤ dysonClusterRadiusSq x :=
      Finset.single_le_sum (f := fun a => (x a-dysonClusterCenter x)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hzero) (sq_nonneg _))
  have hi := sub_eq_zero.mp (he0 i)
  have hj := sub_eq_zero.mp (he0 j)
  exact h (hi.trans hj.symm)

end LevyProbe
