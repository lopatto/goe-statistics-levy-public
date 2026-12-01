module

public import EntryLaw.VarianceMatching
import EntryLaw.RemovalLaplace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The Gaussian exception used with a bounded comparison observable. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace LevyProbe

/-- A union bound over the upper triangle, using the larger diagonal variance. -/
theorem jointWithGOE_gaussianSup_exp_bound {α : ℝ} (law : EntryLaw α)
    {n : ℕ} (hn : 0 < n) :
    (jointWithGOE law n).real {xw | ∃ i : UpperIndex n, 2 < |xw.2 i|} ≤
      2 * (n : ℝ)^2 * Real.exp (-(n : ℝ)) := by
  let P := jointWithGOE law n
  let f (i : UpperIndex n) : Set (UpperEntries n × UpperEntries n) := {xw | 2 < |xw.2 i|}
  let S : Set ℝ := {x | 2 < |x|}
  let L := Real.sqrt (2 * n)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hLsq : L^2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hTail (i : UpperIndex n) : P.real (f i) ≤ 2 * Real.exp (-(n : ℝ)) := by
    have hMap : P.map (fun xw => xw.2 i) = gaussianReal 0 (goeCoordinateVariance i) := by
      change ((levySequence law n).prod (goe n)).map ((Function.eval i) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]
      change (Measure.pi (fun j : UpperIndex n => gaussianReal 0 (goeCoordinateVariance j))).map
        (Function.eval i) = _
      exact (measurePreserving_eval _ i).map_eq
    have hv : (goeCoordinateVariance i : ℝ) ≤ 2 / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn'.le
      split <;> norm_num
    have hCut : L * Real.sqrt (goeCoordinateVariance i) ≤ 2 := by
      refine (sq_le_sq₀ (by positivity) (by norm_num : 0 ≤ (2 : ℝ))).mp ?_
      rw [mul_pow, hLsq, Real.sq_sqrt (by positivity)]
      calc
        _ ≤ (2 * (n : ℝ)) * (2 / n) := mul_le_mul_of_nonneg_left hv (by positivity)
        _ = _ := by field_simp
    have heq : f i = (fun xw : UpperEntries n × UpperEntries n => xw.2 i) ⁻¹' S := rfl
    rw [heq, ← map_measureReal_apply (by fun_prop) hS, hMap]
    have hmono : S ⊆ {x : ℝ | L * Real.sqrt (goeCoordinateVariance i) < |x|} :=
      fun x hx => hCut.trans_lt (show 2 < |x| from hx)
    refine (measureReal_mono hmono).trans ((gaussianReal_abs_tail_le _ hL).trans_eq ?_)
    rw [neg_div, hLsq]
    ring_nf
  have heq : {xw : UpperEntries n × UpperEntries n | ∃ i : UpperIndex n, 2 < |xw.2 i|} =
      ⋃ i, f i := by
    ext xw
    simp [f]
  have hCardNat : Fintype.card (UpperIndex n) ≤ n ^ 2 := by
    simpa [Fintype.card_prod, pow_two] using Fintype.card_le_of_injective
      (Subtype.val : UpperIndex n → Fin n × Fin n) Subtype.val_injective
  have hCard : (Fintype.card (UpperIndex n) : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast hCardNat
  rw [heq]
  calc
    _ ≤ ∑ i, P.real (f i) := measureReal_iUnion_fintype_le f
    _ ≤ ∑ _i : UpperIndex n, 2 * Real.exp (-(n : ℝ)) :=
      Finset.sum_le_sum fun i _ => hTail i
    _ = (Fintype.card (UpperIndex n) : ℝ) * (2 * Real.exp (-(n : ℝ))) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by ring)

/-- `decreaseetasum`: the GOE upper entries exceed two with smaller probability
than any prescribed power of the size. -/
theorem jointWithGOE_gaussianSup_tail {α D : ℝ} (_hD : 0 < D) (law : EntryLaw α) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      (jointWithGOE law n).real {xw | ∃ i : UpperIndex n, 2 < |xw.2 i|} ≤
        (n : ℝ)^(-D) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 + D) * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    simpa only [neg_mul, one_mul, Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2+D) 1 zero_lt_one).comp
        tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2))
  refine ⟨N₀, fun n hn hpos => (jointWithGOE_gaussianSup_exp_bound law hpos).trans ?_⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hpos
  have hbound := hN₀ n hn
  rw [Real.rpow_neg hn'.le, ← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hn' D)).mpr
  · calc
      2 * (n : ℝ)^2 * Real.exp (-(n : ℝ)) * (n : ℝ)^D =
          2 * ((n : ℝ) ^ (2 + D) * Real.exp (-(n : ℝ))) := by
        rw [Real.rpow_add hn', Real.rpow_two]
        ring
      _ ≤ 1 := by linarith

end LevyProbe
