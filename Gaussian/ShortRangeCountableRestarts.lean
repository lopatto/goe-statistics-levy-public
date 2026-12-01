module

public import Gaussian.DysonWindowIntegrableRestart
public import Gaussian.DysonClusterRationalRestart

/-! A countable family of bounded restarts covers all positive original cap lifetimes. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- The nonnegative parts of rational times provide the countable localization index. -/
def dysonRationalRestartTimes : Set ℝ≥0 := range (fun q : ℚ => (q:ℝ).toNNReal)

instance : Countable dysonRationalRestartTimes := Set.countable_range _

/-- For every positive lifetime a positive rational restart lies strictly before it. -/
theorem exists_dysonRationalRestartTime_between {s : ℝ} (hs : 0 < s) :
    ∃ q : dysonRationalRestartTimes, 0 < ((q.val:ℝ≥0):ℝ) ∧ ((q.val:ℝ≥0):ℝ) < s := by
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn hs
  let q : dysonRationalRestartTimes := ⟨(u:ℝ).toNNReal,⟨u,rfl⟩⟩
  exact ⟨q,(Real.coe_toNNReal _ hu.le) ▸ hu,(Real.coe_toNNReal _ hu.le) ▸ hu'⟩

/-- Both the initial observation and the positive-time continuous force lie in some
integer coordinate caps. -/
theorem exists_nat_shortRange_restart_caps {n : ℕ} {q T : ℝ} (hqT : q ≤ T)
    (z : Fin n → ℝ) {d : ℝ → Fin n → ℝ} (hc : ContinuousOn d (Icc q T)) :
    ∃ (L M : ℕ), (∀ i, |z i| ≤ L) ∧ ∀ t ∈ Icc q T, ∀ i, |d t i| ≤ M := by
  let B := dysonWindowRestartForce hqT hc
  obtain ⟨L,hL⟩ := exists_nat_ge ‖z‖
  obtain ⟨M,hM⟩ := exists_nat_ge ‖B‖
  refine ⟨L,M,fun i => ?_,fun t ht i => ?_⟩
  · exact (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i : |z i| ≤ ‖z‖).trans hL
  · let u : Icc (0:ℝ) (T-q) := ⟨t-q,sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 q⟩
    have h := (norm_le_pi_norm (B u) i).trans (B.norm_coe_le_norm u)
    have he : B u = d t := by change d (t-q+q) = d t; rw [sub_add_cancel]
    rw [he] at h
    exact (by simpa only [Real.norm_eq_abs] using h : |d t i| ≤ ‖B‖).trans hM

/-- The earliest sufficiently small gap threshold always survives a positive interval from
a strictly ordered start. -/
theorem exists_shortRange_cap_positive_lifetime {n : ℕ} {T : ℝ} (hT : 0 < T)
    (γ : ℕ → ℝ) (hLim : Tendsto γ atTop (𝓝 0)) (z : Fin (n+1) → ℝ) (hz : StrictMono z)
    (X : ℕ → DysonWindowPath (n+1) T) (hStart : ∀ k, X k ⟨0,left_mem_Icc.2 hT.le⟩ = z) :
    ∃ k, 0 < dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (X k) := by
  have hGap (i : Fin n) : 0 < dysonAdjacentGap z i :=
    sub_pos.mpr (Fin.strictMono_iff_lt_succ.mp hz i)
  have hCaps : ∀ᶠ k in atTop, ∀ i : Fin n, γ k < dysonAdjacentGap z i :=
    eventually_all.mpr fun i => (tendsto_order.mp hLim).2 _ (hGap i)
  obtain ⟨k,hk⟩ := hCaps.exists
  refine ⟨k,dysonWindowFirstHit_pos_of_initial_not_mem hT (isClosed_dysonAdjacentGapBadSet n _) (X k) ?_⟩
  rw [hStart k]
  rintro ⟨i,hi⟩
  exact (hk i).not_ge hi

end LevyProbe
