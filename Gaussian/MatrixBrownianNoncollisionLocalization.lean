module

public import Gaussian.DysonLogObservable
public import Gaussian.GOEMeasurableFrame

/-! Compact sampled safe regions and a globally bounded logarithmic observable. -/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators

namespace LevyProbe

/-- The squared Vandermonde of the ascending real spectrum. -/
def ascendingGOEVandermondeSq {n : ℕ} (x : UpperEntries n) : ℝ :=
  dysonVandermondeSq (ascendingGOEEigenvalue x)

theorem continuous_ascendingGOEVandermondeSq (n : ℕ) :
    Continuous (ascendingGOEVandermondeSq (n := n)) :=
  (continuous_dysonVandermondeSq n).comp (continuous_ascendingGOEEigenvalues n)

/-- A compact set for the stop at large norm or a small Vandermonde. -/
def dysonLogSafeSet (n : ℕ) (R a : ℝ) : Set (UpperEntries n) :=
  {x | ‖x‖ ≤ R ∧ a ≤ ascendingGOEVandermondeSq x}

theorem isCompact_dysonLogSafeSet (n : ℕ) (R a : ℝ) : IsCompact (dysonLogSafeSet n R a) := by
  have hPref : dysonLogSafeSet n R a =
      Metric.closedBall (0 : UpperEntries n) R ∩
        {x | a ≤ ascendingGOEVandermondeSq x} := by
    ext x
    simp [dysonLogSafeSet, Metric.mem_closedBall, dist_zero_right]
  rw [hPref]
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_ascendingGOEVandermondeSq n))

theorem strictMono_ascendingGOEEigenvalue_of_mem_dysonLogSafeSet {n : ℕ} {R a : ℝ}
    (ha : 0 < a) {x : UpperEntries n} (hx : x ∈ dysonLogSafeSet n R a) :
    StrictMono (ascendingGOEEigenvalue x) := by
  have hMono : Monotone (ascendingGOEEigenvalue x) := by
    rw [← eigVec_ofPair_real_eq_ascendingGOEEigenvalue]
    exact Rigidity.eigAsc_monotone (Rigidity.Herm.isHermitian (Rigidity.Herm.ofPair x))
  apply hMono.strictMono_of_injective
  by_contra hinj
  have hPos := ha.trans_le hx.2
  exact hPos.ne' (dysonVandermondeSq_eq_zero_of_not_injective hinj)

/-- A continuous bounded extension of one half of the log squared Vandermonde, obtained
by clipping the positive logarithm argument. -/
def clippedDysonLogVandermonde {n : ℕ} (a b : ℝ) (d : Fin n → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * Real.log (max a (min b (dysonVandermondeSq d)))

theorem continuous_clippedDysonLogVandermonde {n : ℕ} {a b : ℝ} (ha : 0 < a) :
    Continuous (clippedDysonLogVandermonde (n := n) a b) := by
  unfold clippedDysonLogVandermonde
  have hArg : Continuous (fun d : Fin n → ℝ => max a (min b (dysonVandermondeSq d))) :=
    continuous_const.max (continuous_const.min (continuous_dysonVandermondeSq n))
  exact continuous_const.mul (hArg.log fun d => (ha.trans_le (le_max_left _ _)).ne')

theorem clippedDysonLogVandermonde_bounds {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (d : Fin n → ℝ) :
    (2 : ℝ)⁻¹ * Real.log a ≤ clippedDysonLogVandermonde a b d ∧
      clippedDysonLogVandermonde a b d ≤ (2 : ℝ)⁻¹ * Real.log b := by
  let y := max a (min b (dysonVandermondeSq d))
  have hy : 0 < y := ha.trans_le (le_max_left _ _)
  change (2 : ℝ)⁻¹ * Real.log a ≤ (2 : ℝ)⁻¹ * Real.log y ∧
    (2 : ℝ)⁻¹ * Real.log y ≤ (2 : ℝ)⁻¹ * Real.log b
  exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log ha (le_max_left _ _)) (by norm_num),
    mul_le_mul_of_nonneg_left (Real.log_le_log hy (max_le hab (min_le_left _ _))) (by norm_num)⟩

theorem clippedDysonLogVandermonde_eq {n : ℕ} {a b : ℝ} (ha : 0 < a)
    {d : Fin n → ℝ} (hl : a ≤ dysonVandermondeSq d) (hu : dysonVandermondeSq d ≤ b) :
    clippedDysonLogVandermonde a b d = dysonLogVandermonde d := by
  have hd : Function.Injective d := by
    by_contra h
    exact (ha.trans_le hl).ne' (dysonVandermondeSq_eq_zero_of_not_injective h)
  unfold clippedDysonLogVandermonde
  rw [min_eq_right hu, max_eq_right hl, dysonLogVandermonde_eq_half_log_sq hd]

/-- On every small increment from the compact sampled safe region, the globally bounded
observable agrees with the genuine log at both endpoints. This also covers the overshooting
step, whose terminal point need not stay in the sampled safe region. -/
theorem exists_dysonLog_clipping_smallIncrement {n : ℕ} {R : ℝ} :
    ∃ b ≥ 1, ∀ {a : ℝ}, 0 < a → ∃ δ > 0,
      ∀ x ∈ dysonLogSafeSet n R a, ∀ w : UpperEntries n, ‖w‖ < δ →
      clippedDysonLogVandermonde (a/2) b (ascendingGOEEigenvalue x) =
        dysonLogVandermonde (ascendingGOEEigenvalue x) ∧
      clippedDysonLogVandermonde (a/2) b (ascendingGOEEigenvalue (x+w)) =
        dysonLogVandermonde (ascendingGOEEigenvalue (x+w)) := by
  let D := Metric.closedBall (0 : UpperEntries n) (R+1)
  let Q := ascendingGOEVandermondeSq (n := n)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hQ : Continuous Q := continuous_ascendingGOEVandermondeSq n
  obtain ⟨b₀, hb₀⟩ := (hD.image hQ).bddAbove
  let b := max 1 b₀
  have hB (x : UpperEntries n) (hx : x ∈ D) : Q x ≤ b :=
    (hb₀ (mem_image_of_mem Q hx)).trans (le_max_right _ _)
  have hUC := hD.uniformContinuousOn_of_continuous hQ.continuousOn
  refine ⟨b, le_max_left _ _, ?_⟩
  intro a ha
  obtain ⟨δ₀, hδ₀, hClose⟩ := Metric.uniformContinuousOn_iff.1 hUC (a/2) (half_pos ha)
  refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀, ?_⟩
  intro x hx w hw
  have hxD : x ∈ D := by
    change dist x 0 ≤ R+1
    rw [dist_zero_right]
    exact hx.1.trans (by linarith)
  have hyD : x+w ∈ D := by
    change dist (x+w) 0 ≤ R+1
    rw [dist_zero_right]
    exact (norm_add_le x w).trans (add_le_add hx.1 (hw.le.trans (min_le_left _ _)))
  have hDist : dist (x+w) x < δ₀ := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hw.trans_le (min_le_right _ _)
  have hDiff := hClose (x+w) hyD x hxD hDist
  rw [Real.dist_eq] at hDiff
  have hlx : a/2 ≤ Q x := (by linarith : a/2 ≤ a).trans hx.2
  have hly : a/2 ≤ Q (x+w) := by
    have hLower := (abs_lt.mp hDiff).1
    have hBase : a ≤ Q x := hx.2
    linarith
  exact ⟨clippedDysonLogVandermonde_eq (half_pos ha) hlx (hB x hxD),
    clippedDysonLogVandermonde_eq (half_pos ha) hly (hB (x+w) hyD)⟩

end LevyProbe
