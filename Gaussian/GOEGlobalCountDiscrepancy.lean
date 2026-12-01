module

public import Gaussian.GOEGlobalCountSemicircle
public import Gaussian.CountDiscrepancyGrid
public import Gaussian.GOEHalfLineProbability
import Gaussian.OscillatorSemicircleScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform semicircle count discrepancy of the original finite GOE matrix. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology BigOperators

namespace LevyProbe

private theorem countGrid_probability_loss {n : ℕ} (hn : 2 ≤ n) (D : ℝ) :
    ((n : ℝ) + 1) * (n : ℝ) ^ (-(D + 2)) ≤ (n : ℝ) ^ (-D) := by
  have hN₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < (n : ℝ) := by linarith only [hN₂]
  have hCard : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
    nlinarith only [hN₂, sq_nonneg ((n : ℝ) - 2)]
  refine (mul_le_mul_of_nonneg_right hCard (Real.rpow_nonneg hN.le _)).trans_eq ?_
  rw [show -(D + 2) = -D + -2 by ring, Real.rpow_add hN, ← Real.rpow_two,
    mul_left_comm, ← Real.rpow_add hN]
  norm_num

private theorem coordinateCount_real_le_at_later_cut {n : ℕ} (v : Fin n → ℝ) {x y : ℝ} (hxy : x < y) :
    (coordinateCount (Iic x) v : ℝ) ≤ (coordinateCount (Iio y) v : ℝ) := by
  exact_mod_cast coordinateCount_mono_set v (fun _ h => (show _ ≤ x from h).trans_lt hxy)

private theorem abs_count_discrepancy_closed_of_open {n : ℕ} {L c d : ℝ}
    (hL : 0 ≤ L) (hc : 0 < c) (v : Fin n → ℝ) (G : ℝ → ℝ)
    (hStep : ∀ x y, x ≤ y → G y - G x ≤ L * (y - x))
    (hOpen : ∀ r : ℝ, |(coordinateCount (Iio (r / c)) v : ℝ) - G r| ≤ d) :
    ∀ r : ℝ, |(coordinateCount (Iic (r / c)) v : ℝ) - G r| ≤ d := by
  intro r
  let F := (coordinateCount (Iic (r / c)) v : ℝ)
  change |F - G r| ≤ d
  apply abs_le.mpr
  constructor
  · have hSet : Iio (r / c) ⊆ Iic (r / c) := Iio_subset_Iic_self
    have hMono : (coordinateCount (Iio (r / c)) v : ℝ) ≤ F := by
      unfold F
      exact_mod_cast coordinateCount_mono_set v hSet
    linarith only [(abs_le.mp (hOpen r)).1, hMono]
  · apply le_of_forall_pos_le_add
    intro ε hε
    let t := ε / (L + 1)
    have ht : 0 < t := div_pos hε (by positivity)
    have hrt : r < r + t := lt_add_of_pos_right r ht
    have hMono : F ≤ (coordinateCount (Iio ((r + t) / c)) v : ℝ) :=
      coordinateCount_real_le_at_later_cut v ((div_lt_div_iff_of_pos_right hc).mpr hrt)
    have hErr : L * t ≤ ε := by
      unfold t
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < L + 1)).mpr
      nlinarith only [hε]
    have hDiff := hStep r (r + t) hrt.le
    rw [add_sub_cancel_left] at hDiff
    linarith only [(abs_le.mp (hOpen (r + t))).2, hMono, hErr, hDiff]

set_option maxHeartbeats 480000 in
/-- With arbitrary polynomially small exceptional probability, both half-line
count conventions stay within `n^ξ` of the semicircle count at every energy. -/
theorem eventually_exists_goe_global_count_discrepancy_le {ξ : ℝ} (hξ : 0 < ξ) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ G : Set (UpperEntries n), MeasurableSet G ∧
      (goe n).real Gᶜ ≤ (n : ℝ) ^ (-D) ∧
      ∀ M ∈ G, ∀ E : ℝ, let S := (n : ℝ) * ∫ x in Iio E, semicircleDensity x
        |(coordinateCount (Iio E) (sortedEigenvalue M) : ℝ) - S| ≤ (n : ℝ) ^ ξ ∧
        |(coordinateCount (Iic E) (sortedEigenvalue M) : ℝ) - S| ≤ (n : ℝ) ^ ξ := by
  obtain ⟨A, _, B, _, hVariance⟩ := exists_trace_hermiteRestrictionGram_Iio_variance_le_of_turning
  have hξ₂ : 0 < ξ / 2 := by positivity
  have hMean := eventually_abs_hermiteProjectionDiagonal_left_mass_sub_oscillatorSemicircle_le hξ₂
  have hTail := eventually_measureReal_abs_coordinateCount_Iio_sub_trace_ge_le hξ
    (show 0 < (1 / 4 : ℝ) by norm_num) A B (D + 2)
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrowth := ((tendsto_rpow_atTop hξ₂).comp hNat).eventually_ge_atTop (4 : ℝ)
  filter_upwards [hMean, hTail, hGrowth, eventually_ge_atTop (64 : ℕ)] with n hMean hTail hGrowth hn
  have hn' : 0 < n := by omega
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  let c := Real.sqrt ((n : ℝ) / 2)
  let r := hermiteVarianceCutoff n
  let L := Real.sqrt (2 * (n : ℝ))
  let q := (n : ℝ) ^ ξ
  let u := (n : ℝ) ^ (ξ / 2)
  let g := symmetricCountGrid n r
  let F (M : UpperEntries n) (x : ℝ) := (coordinateCount (Iio (x / c)) (sortedEigenvalue M) : ℝ)
  let S := oscillatorSemicircleCount n
  let T (x : ℝ) := (hermiteRestrictionGram n (Iio x)).trace
  let bad (i : Fin (n + 1)) := {M : UpperEntries n | q / 4 ≤ |F M (g i) - T (g i)|}
  let good : Set (UpperEntries n) := (⋃ i, bad i)ᶜ
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hL₂ : L ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  obtain ⟨hr, hrL, hrPot⟩ := hermiteVarianceCutoff_properties hn
  obtain ⟨hSL, hSR⟩ := oscillatorSemicircleCount_varianceCutoff_tails hn
  have hq : q = u ^ 2 := by
    have h := Real.rpow_add hN (ξ / 2) (ξ / 2)
    rw [show ξ / 2 + ξ / 2 = ξ by ring] at h
    exact h.trans (pow_two u).symm
  have hU : 4 ≤ u := hGrowth
  have hUq : u ≤ q / 4 := by
    rw [hq]
    nlinarith only [mul_le_mul_of_nonneg_right hU (show 0 ≤ u by positivity)]
  have hq₁ : 16 ≤ q := by
    rw [hq]
    nlinarith only [hU, sq_nonneg (u - 4)]
  have hMesh : 2 * r * L / n ≤ 4 := by
    apply (div_le_iff₀ hN).mpr
    have h := mul_le_mul_of_nonneg_right hrL hL
    nlinarith only [h, hL₂]
  have hMean' (x : ℝ) : |T x - S x| ≤ u := by
    unfold T S oscillatorSemicircleCount u
    rw [trace_hermiteRestrictionGram_eq_integral_diagonal]
    exact hMean x
  have hBadM (i : Fin (n + 1)) : MeasurableSet (bad i) := by
    have hEigen : Measurable (sortedEigenvalue (n := n)) :=
      Measurable.of_eval measurable_sortedEigenvalue
    have hCount : Measurable (fun M : UpperEntries n => F M (g i)) :=
      (Measurable.of_discrete (f := fun j : ℕ => (j : ℝ))).comp
        ((measurable_coordinateCount measurableSet_Iio).comp hEigen)
    exact (hCount.sub_const (T (g i))).abs measurableSet_Ici
  have hBad (i : Fin (n + 1)) : (goe n).real (bad i) ≤ (n : ℝ) ^ (-(D + 2)) := by
    let x := g i
    have hArg : c * (x / c) = x := by field_simp [hc.ne']
    have hGrid : |x| ≤ r := abs_symmetricCountGrid_le hn' hr.le i
    have hPot : 4 * (2 * (n : ℝ) + 1) ^ (1 / 3 : ℝ) ≤ hermiteModePotential n x := by
      rw [← hrPot]
      have h := pow_le_pow_left₀ (abs_nonneg _) hGrid 2
      rw [sq_abs] at h
      exact sub_le_sub_left h _
    unfold bad F
    change (goe n).real {M : UpperEntries n |
      q / 4 ≤ |(coordinateCount (Iio (x / c)) (sortedEigenvalue M) : ℝ) - T x|} ≤ _
    rw [measureReal_coordinateCount_Iio_goe_eq_ordered hn', hArg]
    have h := hTail x (hVariance n (by omega) x hPot)
    rw [show q / 4 = (1 / 4 : ℝ) * (n : ℝ) ^ ξ by unfold q; ring]
    exact h
  refine ⟨good, MeasurableSet.compl (MeasurableSet.iUnion hBadM), ?_, ?_⟩
  · change (goe n).real ((⋃ i, bad i)ᶜ)ᶜ ≤ _
    rw [compl_compl]
    refine (measureReal_iUnion_fintype_le bad).trans ?_
    refine (Finset.sum_le_sum (fun i _ => hBad i)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact countGrid_probability_loss (by omega) D
  · intro M hM
    have hF : Monotone (F M) := by
      intro x y hxy
      unfold F
      exact_mod_cast coordinateCount_mono_set (sortedEigenvalue M)
        (Iio_subset_Iio ((div_le_div_iff_of_pos_right hc).2 hxy))
    have hF₀ (x : ℝ) : 0 ≤ F M x := Nat.cast_nonneg _
    have hF₁ (x : ℝ) : F M x ≤ n := by
      unfold F
      exact_mod_cast coordinateCount_le (Iio (x / c)) (sortedEigenvalue M)
    have hStep (x y : ℝ) (hxy : x ≤ y) : S y - S x ≤ L * (y - x) :=
      oscillatorSemicircleCount_sub_le n hxy
    have hGrid (i : Fin (n + 1)) : |F M (g i) - S (g i)| ≤ q / 2 := by
      have hNot : M ∉ bad i := fun h => hM (mem_iUnion.mpr ⟨i, h⟩)
      have hGood : |F M (g i) - T (g i)| ≤ q / 4 :=
        (lt_of_not_ge (show ¬ q / 4 ≤ |F M (g i) - T (g i)| from hNot)).le
      exact (abs_sub_le _ _ _).trans ((add_le_add hGood ((hMean' _).trans hUq)).trans_eq (by ring))
    have hAll (x : ℝ) : |F M x - S x| ≤ q := by
      have h := abs_sub_le_of_symmetricCountGrid hn' hr hF (oscillatorSemicircleCount_monotone n)
        hF₀ hF₁ (oscillatorSemicircleCount_nonneg n) (oscillatorSemicircleCount_le_total hn')
        hL hStep (by norm_num : 0 ≤ (4 : ℝ)) hSL hSR hGrid x
      exact h.trans (by linarith only [hMesh, hq₁])
    have hClosed := abs_count_discrepancy_closed_of_open hL hc (sortedEigenvalue M) S hStep hAll
    intro E
    have hE : c * E / c = E := mul_div_cancel_left₀ E hc.ne'
    have hScale := integral_Iio_oscillatorSemicircleDensity_scale hn' E
    have hS : S (c * E) = (n : ℝ) * ∫ x in Iio E, semicircleDensity x := hScale
    have hOpen := hAll (c * E)
    unfold F at hOpen
    rw [hE, hS] at hOpen
    have hC := hClosed (c * E)
    rw [hE, hS] at hC
    exact ⟨hOpen, hC⟩

end LevyProbe
