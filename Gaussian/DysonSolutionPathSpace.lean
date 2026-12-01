module

public import Gaussian.DysonCommonSignal
public import Gaussian.MatrixBrownianDyadicGrid
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Gaussian.DysonTimePartitionIntegral
import Mathlib.Analysis.SpecificLimits.Basic

/-! Compact-time continuous paths and measurable drift quadratures for the Dyson law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Rigidity Set Topology
open scoped NNReal BigOperators

namespace LevyProbe

/-- The continuous vector paths on a compact time window. -/
abbrev DysonWindowPath (n : ℕ) (T : ℝ) := C(Icc (0:ℝ) T, Fin n → ℝ)

/-- Extend a compact-window path constantly beyond each of its two endpoints. -/
def extendDysonWindowPath {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : DysonWindowPath n T) (t : ℝ) : Fin n → ℝ :=
  x (projIcc 0 T hT t)

theorem continuous_extendDysonWindowPath {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : DysonWindowPath n T) :
    Continuous (extendDysonWindowPath hT x) :=
  x.continuous.comp continuous_projIcc

theorem extendDysonWindowPath_of_mem {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : DysonWindowPath n T)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : extendDysonWindowPath hT x t = x ⟨t, ht⟩ := by
  rw [extendDysonWindowPath, projIcc_of_mem _ ht]

/-- Each coordinate of the reciprocal-gap drift is Borel, with the real inverse totalized at
zero. The continuity statement used for solutions restricts to the distinct chamber. -/
theorem measurable_dysonRepulsion_coordinate {n : ℕ} (i : Fin n) :
    Measurable (fun x : Fin n → ℝ => dysonRepulsion x i) := by
  unfold dysonRepulsion
  apply Measurable.const_mul
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_pi_apply i).sub (measurable_pi_apply j)).inv

/-- Continuous particle paths that stay in the distinct chamber have continuous drift. -/
theorem continuous_dysonRepulsion_coordinate {n : ℕ} {A : Type*} [TopologicalSpace A]
    {x : A → Fin n → ℝ} (hX : Continuous x) (hSimple : ∀ t, StrictMono (x t)) (i : Fin n) :
    Continuous (fun t => dysonRepulsion (x t) i) := by
  unfold dysonRepulsion
  apply Continuous.const_mul
  refine continuous_finsetSum _ fun j hj => ?_
  have hi : Continuous (fun t => x t i) := (continuous_apply i).comp hX
  have hj' : Continuous (fun t => x t j) := (continuous_apply j).comp hX
  exact (hi.sub hj').inv₀ fun t => sub_ne_zero.mpr (fun h =>
    (Finset.ne_of_mem_erase hj).symm ((hSimple t).injective h))

/-- Every capped dyadic node lies at or before the terminal time. -/
theorem matrixBrownianDyadicTime_le_length (r : ℝ≥0) (k j : ℕ) :
    matrixBrownianDyadicTime r k j ≤ r := by
  let q : ℕ := 2^k
  have h : ((min j q : ℕ) : ℝ≥0) ≤ (q : ℝ≥0) := by
    exact_mod_cast min_le_right j q
  change (↑(min j q) : ℝ≥0) * (r/(2:ℝ≥0)^k) ≤ r
  calc
    _ ≤ (q : ℝ≥0) * (r/(2:ℝ≥0)^k) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = r := by
      change (((2:ℕ)^k : ℕ) : ℝ≥0) * (r/(2:ℝ≥0)^k) = _
      rw [← matrixBrownianDyadicTime_eq_of_le r (show (2:ℕ)^k ≤ 2^k from le_rfl)]
      exact matrixBrownianDyadicTime_last r k

/-- The dyadic grid on `[0,v]` viewed as points of the containing compact time window. -/
def dysonWindowDyadicNode {T : ℝ} (v : Icc (0:ℝ) T) (k j : ℕ) : Icc (0:ℝ) T :=
  ⟨(matrixBrownianDyadicTime v.val.toNNReal k j : ℝ), NNReal.coe_nonneg _,
    (NNReal.coe_le_coe.2 (matrixBrownianDyadicTime_le_length v.val.toNNReal k j)).trans
      ((Real.coe_toNNReal _ v.property.1).le.trans v.property.2)⟩

/-- The scalar Dyson drift Riemann sum from time zero to `v` on its left dyadic mesh. -/
def dysonWindowDriftSum {n : ℕ} {T : ℝ} (v : Icc (0:ℝ) T) (i : Fin n) (k : ℕ)
    (x : DysonWindowPath n T) : ℝ :=
  ∑ j ∈ Finset.range ((2:ℕ)^k),
    ((dysonWindowDyadicNode v k (j+1)).val - (dysonWindowDyadicNode v k j).val) *
      dysonRepulsion (x (dysonWindowDyadicNode v k j)) i

theorem measurable_dysonWindowDriftSum {n : ℕ} {T : ℝ} (v : Icc (0:ℝ) T) (i : Fin n) (k : ℕ) :
    Measurable (dysonWindowDriftSum v i k) := by
  unfold dysonWindowDriftSum
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_dysonRepulsion_coordinate i).comp (ContinuousMap.measurable_eval _)).const_mul _

/-- The dyadic quadratures of every collision-free compact-window path converge to its
actual drift integral. -/
theorem tendsto_dysonWindowDriftSum {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : DysonWindowPath n T)
    (hSimple : ∀ t, StrictMono (x t)) (v : Icc (0:ℝ) T) (i : Fin n) :
    Tendsto (fun k => dysonWindowDriftSum v i k x) atTop
      (𝓝 (∫ u in (0:ℝ)..v.val, dysonRepulsion (extendDysonWindowPath hT x u) i)) := by
  let u (k j : ℕ) : ℝ := (matrixBrownianDyadicTime v.val.toNNReal k j : ℝ)
  let m (k : ℕ) := (2:ℕ)^k
  let f (u : ℝ) := dysonRepulsion (extendDysonWindowPath hT x u) i
  have hf : Continuous f := continuous_dysonRepulsion_coordinate
    (continuous_extendDysonWindowPath hT x) (fun t => hSimple (projIcc 0 T hT t)) i
  have hu (k : ℕ) : Monotone (u k) := fun _ _ h => NNReal.coe_le_coe.2
    (monotone_matrixBrownianDyadicTime v.val.toNNReal k h)
  have h₀ (k : ℕ) : u k 0 = 0 := by simp [u]
  have h₁ (k : ℕ) : u k (m k) = v.val := by simp [u,m,Real.coe_toNNReal _ v.property.1]
  have hGive (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k in atTop, ∀ j < m k, u k (j+1)-u k j < δ := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
    have hLim : Tendsto (fun k => (v.val.toNNReal : ℝ)/(2:ℝ)^k) atTop (𝓝 0) := by
      simpa only [inv_pow, ← div_eq_mul_inv, mul_zero] using h.const_mul (v.val.toNNReal : ℝ)
    filter_upwards [hLim.eventually_lt_const hδ] with k hk
    intro j hj
    rw [← NNReal.coe_sub (monotone_matrixBrownianDyadicTime v.val.toNNReal k (Nat.le_succ j)),
      matrixBrownianDyadicTime_step _ hj]
    exact hk
  have hSum := tendsto_leftSum_intervalIntegral_of_continuousOn v.property.1 hf.continuousOn
    u m hu h₀ h₁ hGive
  apply hSum.congr'
  refine Eventually.of_forall fun k => Finset.sum_congr rfl fun j _ => ?_
  have hj : u k j ∈ Icc (0:ℝ) T := (dysonWindowDyadicNode v k j).property
  change (u k (j+1)-u k j) * dysonRepulsion (extendDysonWindowPath hT x (u k j)) i =
    (u k (j+1)-u k j) * dysonRepulsion (x (dysonWindowDyadicNode v k j)) i
  rw [extendDysonWindowPath_of_mem _ _ hj]
  rfl

end LevyProbe
