module

public import Gaussian.DysonClusterCriticalDimension
public import Gaussian.DysonClusterLyapunov
public import Gaussian.DysonClusterRadiusStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive radial generator for an ordered cluster with at least one adjacent unit edge. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- At variance rate `2/N`, radial repulsion and the centered Brownian trace
supply at least the critical dimension. A bounded exterior perturbation
then leaves the clipped log-square-root generator nonnegative on its core. -/
theorem dysonCluster_barrierGenerator_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (x drift force : ι → ℝ) (C : ι → ι → ℝ) (hC : ∀ i j, 0 ≤ C i j)
    (hSym : ∀ i j, C j i = C i j) {i j : ι} (hij : i ≠ j) (hPair : 1 ≤ C i j)
    (hGap : ∀ a b, C a b ≠ 0 → x a ≠ x b) {N M c : ℝ} (hN : 0 < N)
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hForce : ∀ i, |force i| ≤ M)
    (hDrift : ∀ i, drift i = N⁻¹*(∑ j, C i j/(x i-x j))+force i)
    {f : ℝ → ℝ} :
    let v := 2/N
    let R := dysonClusterRadiusSq x
    let F := 2*(Real.sqrt (Fintype.card ι:ℝ)*M)
    0 < R → F*Real.sqrt R ≤ v/2 → 4*F ≤ c*v →
    deriv f R = 1/R+c/(2*Real.sqrt R) →
    deriv (deriv f) R = -1/R^2-c/(4*R*Real.sqrt R) →
    0 ≤ deriv f R*((Fintype.card ι-1:ℝ)*v+2*dysonClusterCenteredDot x drift)+
      deriv (deriv f) R*(4*v*R)/2 := by
  intro v R F hR hSmall hComp hf₁ hf₂
  let d := (Fintype.card ι:ℝ)-1+(∑ a, ∑ b, C a b)/2
  let J := 2*dysonClusterCenteredDot x force
  have hd : 2 ≤ d := two_le_dysonCluster_dimension_of_unit_pair C hC hSym hij hPair
  have hv : 0 < v := div_pos (by norm_num) hN
  have hJ : -F*Real.sqrt R ≤ J := by
    have hForce' := abs_sum_dysonClusterCenteredForce_le x force hM hForce
    change |dysonClusterCenteredDot x force| ≤ Real.sqrt R*(Real.sqrt (Fintype.card ι:ℝ)*M) at hForce'
    have h := neg_le_neg hForce'
    unfold J F
    nlinarith only [h,neg_abs_le (dysonClusterCenteredDot x force)]
  have hD : 2*dysonClusterCenteredDot x drift = N⁻¹*(∑ a, ∑ b, C a b)+J := by
    unfold J dysonClusterCenteredDot
    simp only [hDrift]
    exact dysonCluster_centered_drift_eq x force C N hSym hGap
  have hEq : (Fintype.card ι-1:ℝ)*v+2*dysonClusterCenteredDot x drift = v*d+J := by
    rw [hD]
    unfold d v
    field_simp [hN.ne']
    ring
  rw [hEq,hf₁,hf₂]
  exact dyson_cluster_logSqrt_drift_nonneg hR hv hd hc hJ hSmall hComp

end LevyProbe
