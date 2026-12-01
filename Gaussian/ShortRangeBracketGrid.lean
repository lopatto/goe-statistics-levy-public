module

public import Gaussian.ShortRangeTimeEnvelopes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Left-mesh bounds for the deterministic comparison bracket envelope. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace LevyProbe

/-- The left sum of a decreasing function differs from its integral
by at most one mesh size times the function's total decrease. -/
theorem leftGrid_sum_le_integral_add_mesh {a b mesh : ℝ} (nodes : ℕ → ℝ) (m : ℕ)
    (hNodes : Monotone nodes) (hLeft : nodes 0 = a) (hRight : nodes m = b)
    (hMesh : ∀ j < m, nodes (j+1)-nodes j ≤ mesh) (f : ℝ → ℝ)
    (hContinuous : ContinuousOn f (Icc a b)) (hDecrease : AntitoneOn f (Icc a b)) :
    (∑ j ∈ Finset.range m, (nodes (j+1)-nodes j)*f (nodes j)) ≤
      (∫ t in a..b, f t) + mesh*(f a-f b) := by
  have hNode (j : ℕ) (hj : j ≤ m) : nodes j ∈ Icc a b :=
    ⟨hLeft ▸ hNodes (Nat.zero_le j),hRight ▸ hNodes hj⟩
  have hCell (j : ℕ) (hj : j < m) : Icc (nodes j) (nodes (j+1)) ⊆ Icc a b :=
    Icc_subset_Icc (hNode j hj.le).1 (hNode (j+1) (Nat.succ_le_of_lt hj)).2
  have hInt (j : ℕ) (hj : j < m) : IntervalIntegrable f volume (nodes j) (nodes (j+1)) :=
    ContinuousOn.intervalIntegrable_of_Icc (hNodes (Nat.le_succ j)) (hContinuous.mono (hCell j hj))
  have hStep (j : ℕ) (hj : j ∈ Finset.range m) :
      (nodes (j+1)-nodes j)*f (nodes j) ≤ (∫ t in nodes j..nodes (j+1), f t) +
        mesh*(f (nodes j)-f (nodes (j+1))) := by
    have h := Finset.mem_range.mp hj
    have hOrder := hNodes (Nat.le_succ j)
    have hLower := intervalIntegral.integral_mono_on (μ := volume) hOrder intervalIntegrable_const (hInt j h)
      (fun u hu => hDecrease (hCell j h hu) (hNode (j+1) (Nat.succ_le_of_lt h)) hu.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hLower
    have hGap := sub_nonneg.mpr (hDecrease (hNode j h.le) (hNode (j+1) (Nat.succ_le_of_lt h)) hOrder)
    have hWidth := mul_le_mul_of_nonneg_right (hMesh j h) hGap
    nlinarith only [hLower,hWidth]
  refine (Finset.sum_le_sum hStep).trans_eq ?_
  have hTel : (∑ j ∈ Finset.range m, (f (nodes j)-f (nodes (j+1)))) = f a-f b := by
    rw [Finset.sum_range_sub' (fun j => f (nodes j)) m,hLeft,hRight]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hTel,intervalIntegral.sum_integral_adjacent_intervals hInt,hLeft,hRight]

/-- The unit-scale bracket envelope at smoothing start `s₁`. -/
def shortRangeBracketEnvelope (s₀ s₁ t : ℝ) : ℝ :=
  ((t+s₁)^3)⁻¹ * ((t-s₁+s₀)^2)⁻¹

/-- The bracket envelope integrated from a prescribed lower observation time. -/
def shortRangeBracketBudget (s₀ s₁ a : ℝ) : ℝ :=
  ((a+s₁)^3)⁻¹ * (a-s₁+s₀)⁻¹

theorem shortRangeBracketBudget_pos {s₀ s₁ a : ℝ} (h₀ : 0 < s₀) (h₁ : 0 < s₁) (ha : s₁ ≤ a) :
    0 < shortRangeBracketBudget s₀ s₁ a := by
  unfold shortRangeBracketBudget
  have hA : 0 < a+s₁ := by linarith only [h₁,ha]
  have hQ : 0 < a-s₁+s₀ := by linarith only [h₀,ha]
  positivity

/-- `universalityperturbation2`: every sufficiently fine grid has at
most twice the continuum bracket budget from the fixed lower endpoint. -/
theorem eventually_shortRangeBracketEnvelope_grid_le {s₀ s₁ a b : ℝ} (h₀ : 0 < s₀) (h₁ : 0 < s₁)
    (ha : s₁ ≤ a) (hab : a ≤ b) (nodes : ℕ → ℕ → ℝ) (steps : ℕ → ℕ)
    (hNodes : ∀ m, Monotone (nodes m)) (hLeft : ∀ m, nodes m 0 = a) (hRight : ∀ m, nodes m (steps m) = b)
    (mesh : ℕ → ℝ) (hMesh : ∀ m j, j < steps m → nodes m (j+1)-nodes m j ≤ mesh m)
    (hMeshZero : Tendsto mesh atTop (𝓝 0)) :
    ∀ᶠ m in atTop, (∑ j ∈ Finset.range (steps m), (nodes m (j+1)-nodes m j)*
      shortRangeBracketEnvelope s₀ s₁ (nodes m j)) ≤ 2*shortRangeBracketBudget s₀ s₁ a := by
  let f := shortRangeBracketEnvelope s₀ s₁
  let V := shortRangeBracketBudget s₀ s₁ a
  have hV : 0 < V := shortRangeBracketBudget_pos h₀ h₁ ha
  have hP (t : ℝ) (ht : a ≤ t) : 0 < t+s₁ := by linarith only [h₁,ha,ht]
  have hQ (t : ℝ) (ht : a ≤ t) : 0 < t-s₁+s₀ := by linarith only [h₀,ha,ht]
  have hF (t : ℝ) (ht : a ≤ t) : 0 ≤ f t := by
    have hp := hP t ht
    have hq := hQ t ht
    dsimp only [f,shortRangeBracketEnvelope]
    positivity
  have hCont : ContinuousOn f (Icc a b) := by
    unfold f shortRangeBracketEnvelope
    refine (((continuous_id.add continuous_const).pow 3).continuousOn.inv₀ ?_).mul
      ((((continuous_id.sub continuous_const).add continuous_const).pow 2).continuousOn.inv₀ ?_)
    · intro t ht
      exact pow_ne_zero _ (hP t ht.1).ne'
    · intro t ht
      exact pow_ne_zero _ (hQ t ht.1).ne'
  have hAnti : AntitoneOn f (Icc a b) := by
    intro u hu t ht hut
    have hp := (inv_le_inv₀ (pow_pos (hP t ht.1) 3) (pow_pos (hP u hu.1) 3)).mpr
      (pow_le_pow_left₀ (hP u hu.1).le (add_le_add hut le_rfl) 3)
    have hq := (inv_le_inv₀ (pow_pos (hQ t ht.1) 2) (pow_pos (hQ u hu.1) 2)).mpr
      (pow_le_pow_left₀ (hQ u hu.1).le (add_le_add (sub_le_sub_right hut _) le_rfl) 2)
    exact mul_le_mul hp hq (inv_nonneg.mpr (sq_nonneg _)) (inv_nonneg.mpr (pow_pos (hP u hu.1) 3).le)
  have hInt : (∫ t in a..b, f t) ≤ V := integral_shortRangeBracketEnvelope_le h₀ h₁ ha hab
  let c := V/(f a+1)
  have hC : 0 < c := div_pos hV (by have := hF a le_rfl; positivity)
  filter_upwards [hMeshZero.eventually_lt_const hC] with m hm
  have hMx : mesh m*(f a-f b) ≤ V := by
    have hDiff : 0 ≤ f a-f b := sub_nonneg.mpr (hAnti ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab)
    have hB : f a-f b ≤ f a+1 := by linarith only [hF b hab]
    exact ((mul_le_mul_of_nonneg_right hm.le hDiff).trans (mul_le_mul_of_nonneg_left hB hC.le)).trans_eq
      (div_mul_cancel₀ V (by have := hF a le_rfl; positivity))
  have hLeftBound := leftGrid_sum_le_integral_add_mesh (nodes m) (steps m) (hNodes m) (hLeft m) (hRight m)
    (hMesh m) f hCont hAnti
  exact hLeftBound.trans ((add_le_add hInt hMx).trans_eq (two_mul _).symm)

end LevyProbe
