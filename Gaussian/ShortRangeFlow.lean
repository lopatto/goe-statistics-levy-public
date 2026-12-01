module

public import Gaussian.ShortRangeEnergy
import Mathlib.Analysis.ODE.ExistUnique

/-! Construction of the finite time-inhomogeneous short-range flow. -/

@[expose] public section

noncomputable section

open Metric Set
open scoped BigOperators NNReal Topology

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

private theorem norm_shortRangeGenerator_le {rate : ι → ι → ℝ} (R : ℝ≥0)
    (hRate : ∀ i j, |rate i j| ≤ R) (v : ι → ℝ) :
    ‖shortRangeGenerator rate v‖ ≤ (2 * Fintype.card ι * (R : ℝ)) * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  unfold shortRangeGenerator
  calc
    _ ≤ ∑ j, ‖rate i j * (v j - v i)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, (R : ℝ) * (2 * ‖v‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Real.norm_eq_abs (rate i j)]
      have hd : ‖v j - v i‖ ≤ 2 * ‖v‖ :=
        (norm_sub_le _ _).trans (by
          rw [two_mul]
          exact add_le_add (norm_le_pi_norm v j) (norm_le_pi_norm v i))
      exact mul_le_mul (hRate i j) hd (norm_nonneg _) R.coe_nonneg
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem continuousOn_shortRangeGenerator {rate : ℝ → ι → ι → ℝ} {s : Set ℝ}
    (hr : ∀ i j, ContinuousOn (fun t => rate t i j) s) (v : ι → ℝ) :
    ContinuousOn (fun t => shortRangeGenerator (rate t) v) s := by
  apply continuousOn_pi.mpr
  intro i
  unfold shortRangeGenerator
  exact continuousOn_finsetSum _ fun j _ => (hr i j).mul continuousOn_const

/-- `universalityperturbation2`: uniform short-interval existence for bounded
continuous edge rates, on a time step independent of the initial vector. -/
theorem exists_shortRangeSolutionOn_small {rate : ℝ → ι → ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    (R : ℝ≥0) (hCont : ∀ i j, ContinuousOn (fun t => rate t i j) (Icc a b))
    (hRate : ∀ t ∈ Icc a b, ∀ i j, |rate t i j| ≤ R)
    (hStep : (4 * Fintype.card ι * (R : ℝ)) * (b - a) ≤ 1) (v : ι → ℝ) :
    ∃ f : ℝ → ι → ℝ, f a = v ∧ ShortRangeSolutionOn rate f (Icc a b) := by
  let d : ℝ≥0 := ‖v‖₊ + 1
  let K : ℝ≥0 := 2 * Fintype.card ι * R
  let L : ℝ≥0 := K * (2 * d)
  let a₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  have hK (t : ℝ) (ht : t ∈ Icc a b) (u : ι → ℝ) :
      ‖shortRangeGenerator (rate t) u‖ ≤ (K : ℝ) * ‖u‖ := by
    simpa [K] using norm_shortRangeGenerator_le R (hRate t ht) u
  have hPicard : IsPicardLindelof (fun t => shortRangeGenerator (rate t)) a₀ v d 0 L K := by
    constructor
    · intro t ht
      refine (LipschitzWith.of_dist_le_mul ?_).lipschitzOnWith
      intro u w
      simp only [dist_eq_norm, ← shortRangeGenerator_sub]
      exact hK t ht (u - w)
    · intro u _
      exact continuousOn_shortRangeGenerator hCont u
    · intro t ht u hu
      have hdist : ‖u - v‖ ≤ (d : ℝ) := by
        simpa only [mem_closedBall, dist_eq_norm] using hu
      have hv : ‖v‖ ≤ (d : ℝ) := by simp [d]
      have hu' : ‖u‖ ≤ 2 * (d : ℝ) := by
        calc
          ‖u‖ = ‖u - v + v‖ := by rw [sub_add_cancel]
          _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      exact (hK t ht u).trans (by
        simpa [L] using mul_le_mul_of_nonneg_left hu' K.coe_nonneg)
    · change (L : ℝ) * max (b - a) (a - a) ≤ (d : ℝ) - 0
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab), sub_zero]
      have hs : (2 * (K : ℝ)) * (b - a) ≤ 1 := by
        simpa [K, show (2 : ℝ) * (2 * Fintype.card ι * (R : ℝ)) =
          4 * Fintype.card ι * (R : ℝ) by ring] using hStep
      calc
        _ = ((2 * (K : ℝ)) * (b - a)) * (d : ℝ) := by
          simp only [L, NNReal.coe_mul, NNReal.coe_ofNat]
          ring
        _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs d.coe_nonneg
  exact hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- `universalityperturbation2`: adjacent short-range solutions glue when the
terminal value of the first equals the initial value of the second. -/
theorem ShortRangeSolutionOn.glue {rate : ℝ → ι → ι → ℝ} {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) {f g : ℝ → ι → ℝ}
    (hf : ShortRangeSolutionOn rate f (Icc a m)) (hg : ShortRangeSolutionOn rate g (Icc m b))
    (heq : f m = g m) :
    ShortRangeSolutionOn rate (fun t => if t ≤ m then f t else g t) (Icc a b) := by
  let u (t : ℝ) := if t ≤ m then f t else g t
  have hLeft : EqOn u f (Icc a m) := fun t ht => ite_eq_left ht.2
  have hRight : EqOn u g (Icc m b) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with he | hl
    · simpa only [← he, u, le_refl, ite_true] using heq
    · exact ite_eq_right (not_le_of_gt hl)
  intro t ht
  have hl : HasDerivWithinAt u (shortRangeGenerator (rate t) (u t)) (Icc a m) t := by
    by_cases hl : t ∈ Icc a m
    · rw [hLeft hl]
      exact (hf t hl).congr_of_mem hLeft hl
    · exact HasFDerivWithinAt.of_notMem_closure (by simpa only [isClosed_Icc.closure_eq] using hl)
  have hr : HasDerivWithinAt u (shortRangeGenerator (rate t) (u t)) (Icc m b) t := by
    by_cases hr : t ∈ Icc m b
    · rw [hRight hr]
      exact (hg t hr).congr_of_mem hRight hr
    · exact HasFDerivWithinAt.of_notMem_closure (by simpa only [isClosed_Icc.closure_eq] using hr)
  rw [← Icc_union_Icc_eq_Icc ham hmb]
  exact hl.union hr


/-- `universalityperturbation2`: bounded continuous rates admit a solution
throughout any compact forward time interval. -/
theorem exists_shortRangeSolutionOn_of_bound {rate : ℝ → ι → ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    (R : ℝ≥0) (hCont : ∀ i j, ContinuousOn (fun t => rate t i j) (Icc a b))
    (hRate : ∀ t ∈ Icc a b, ∀ i j, |rate t i j| ≤ R) (v : ι → ℝ) :
    ∃ f : ℝ → ι → ℝ, f a = v ∧ ShortRangeSolutionOn rate f (Icc a b) := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((4 * Fintype.card ι * (R : ℝ)) * (b - a))
  let m := k + 1
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  let t (j : ℕ) := a + (b - a) * (j : ℝ) / (m : ℝ)
  have ht0 : t 0 = a := by simp [t]
  have htm : t m = b := by
    simp only [t]
    rw [mul_div_cancel_right₀ _ hm.ne']
    ring
  have hmono : Monotone t := by
    intro j₁ j₂ hj
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (sub_nonneg.mpr hab)) hm.le) a
  have hsmall (j : ℕ) :
      (4 * Fintype.card ι * (R : ℝ)) * (t (j + 1) - t j) ≤ 1 := by
    have hd : t (j + 1) - t j = (b - a) / (m : ℝ) := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      ring
    rw [hd, ← mul_div_assoc, div_le_one hm]
    exact hk.trans (Nat.cast_le.mpr (Nat.le_succ k))
  have hbase : ∃ f : ℝ → ι → ℝ, f a = v ∧ ShortRangeSolutionOn rate f (Icc a (t 0)) := by
    rw [ht0]
    have hsub : Icc a a ⊆ Icc a b := Icc_subset_Icc_right hab
    exact exists_shortRangeSolutionOn_small le_rfl R
      (fun i j => (hCont i j).mono hsub) (fun u hu => hRate u (hsub hu))
      (by rw [sub_self, mul_zero]; norm_num) v
  have hExtend : ∀ j ≤ m, ∃ f : ℝ → ι → ℝ, f a = v ∧ ShortRangeSolutionOn rate f (Icc a (t j)) := by
    intro j
    induction j with
    | zero => exact fun _ => hbase
    | succ j ih =>
      intro hj
      obtain ⟨f, hfa, hf⟩ := ih (Nat.le_of_succ_le hj)
      have hLeft : a ≤ t j := ht0 ▸ hmono (Nat.zero_le j)
      have hRight : t (j + 1) ≤ b := htm ▸ hmono hj
      have hsub : Icc (t j) (t (j+1)) ⊆ Icc a b := Icc_subset_Icc hLeft hRight
      have hj' : t j ≤ t (j+1) := hmono (Nat.le_succ j)
      obtain ⟨g, hgt, hg⟩ := exists_shortRangeSolutionOn_small hj' R
        (fun i l => (hCont i l).mono hsub) (fun u hu => hRate u (hsub hu)) (hsmall j) (f (t j))
      refine ⟨fun u => if u ≤ t j then f u else g u, ?_, hf.glue hLeft hj' hg hgt.symm⟩
      exact (ite_eq_left hLeft).trans hfa
  simpa only [htm] using hExtend m le_rfl

/-- `universalityperturbation2`: continuous finite edge rates admit a
short-range solution on the full compact interval. -/
theorem exists_shortRangeSolutionOn {rate : ℝ → ι → ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hCont : ∀ i j, ContinuousOn (fun t => rate t i j) (Icc a b)) (v : ι → ℝ) :
    ∃ f : ℝ → ι → ℝ, f a = v ∧ ShortRangeSolutionOn rate f (Icc a b) := by
  have hc : ContinuousOn rate (Icc a b) :=
    continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hCont i))
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hc.norm).bddAbove
  let R : ℝ≥0 := B.toNNReal
  apply exists_shortRangeSolutionOn_of_bound hab R hCont _ v
  intro t ht i j
  have h : ‖rate t‖ ≤ B := hB (mem_image_of_mem _ ht)
  calc
    |rate t i j| = ‖rate t i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖rate t i‖ := norm_le_pi_norm _ _
    _ ≤ ‖rate t‖ := norm_le_pi_norm _ _
    _ ≤ (R : ℝ) := h.trans (Real.le_coe_toNNReal _)

end LevyProbe
