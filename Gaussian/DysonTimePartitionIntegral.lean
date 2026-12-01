module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Continuous Dyson drifts integrated by left sums on deterministic vanishing meshes. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Interval Topology

namespace LevyProbe

/-- A continuous real drift on a compact interval is integrated by left sums for any sequence
of partitions with uniformly vanishing maximum width. -/
theorem tendsto_leftSum_intervalIntegral_of_continuousOn {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (t : ℕ → ℕ → ℝ) (m : ℕ → ℕ)
    (ht : ∀ k, Monotone (t k)) (h₀ : ∀ k, t k 0 = a) (h₁ : ∀ k, t k (m k) = b)
    (hMesh : ∀ δ > (0:ℝ), ∀ᶠ k in atTop, ∀ j < m k, t k (j+1)-t k j < δ) :
    Tendsto (fun k => ∑ j ∈ Finset.range (m k), (t k (j+1)-t k j) * f (t k j)) atTop
      (𝓝 (∫ v in a..b, f v)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε/(b-a+1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hClose⟩ := Metric.uniformContinuousOn_iff.1 hUC η hη
  filter_upwards [hMesh δ hδ] with k hk
  have hSub (j : ℕ) (hj : j < m k) : Icc (t k j) (t k (j+1)) ⊆ Icc a b := by
    intro v hv
    exact ⟨((h₀ k).symm.trans_le (ht k (Nat.zero_le j))).trans hv.1,
      hv.2.trans ((ht k (Nat.succ_le_of_lt hj)).trans_eq (h₁ k))⟩
  have hInt (j : ℕ) (hj : j < m k) : IntervalIntegrable f volume (t k j) (t k (j+1)) :=
    (hf.mono (hSub j hj)).intervalIntegrable_of_Icc (ht k (Nat.le_succ j))
  have hCell (j : ℕ) (hj : j < m k) :
      ‖(t k (j+1)-t k j)*f (t k j) - ∫ v in t k j..t k (j+1), f v‖ ≤
        η*(t k (j+1)-t k j) := by
    have hle : t k j ≤ t k (j+1) := ht k (Nat.le_succ j)
    have hAbs (v : ℝ) (hv : v ∈ Ι (t k j) (t k (j+1))) : ‖f (t k j)-f v‖ ≤ η := by
      rw [uIoc_of_le hle] at hv
      have hv' : v ∈ Icc (t k j) (t k (j+1)) := ⟨hv.1.le, hv.2⟩
      have hd : dist (t k j) v < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv.1.le), neg_sub]
        exact (sub_le_sub_right hv.2 _).trans_lt (hk j hj)
      exact le_of_lt (hClose _ (hSub j hj ⟨le_rfl, hle⟩) _ (hSub j hj hv') hd)
    calc
      _ = ‖∫ v in t k j..t k (j+1), f (t k j)-f v‖ := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hInt j hj),
          intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hle), mul_comm η] using
          intervalIntegral.norm_integral_le_of_norm_le_const hAbs
  have hAdd := intervalIntegral.sum_integral_adjacent_intervals hInt
  rw [h₀ k, h₁ k] at hAdd
  rw [dist_eq_norm, ← hAdd, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range (m k), ‖(t k (j+1)-t k j)*f (t k j) -
        ∫ v in t k j..t k (j+1), f v‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (m k), η*(t k (j+1)-t k j) :=
      Finset.sum_le_sum fun j hj => hCell j (Finset.mem_range.1 hj)
    _ = η*(b-a) := by rw [← Finset.mul_sum, Finset.sum_range_sub, h₀ k, h₁ k]
    _ < η*(b-a+1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
    _ = ε := div_mul_cancel₀ _ (by linarith)

end LevyProbe
