module

public import Gaussian.GOEGUEEdgeVariance
import Gaussian.GOEDyadicSquareEnvelope
import Mathlib.Data.Nat.Log

/-! Uniform logarithmic variance throughout the central bulk cut window. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set TauCeti
open scoped BigOperators

namespace LevyProbe

private theorem hermiteProjectionDiagonal_bound_central {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ^ 2 ≤ (n : ℝ) / 2) :
    hermiteProjectionDiagonal n x ≤ 20 * hermiteFunction 0 0 ^ 2 * Real.sqrt n := by
  let C := hermiteFunction 0 0 ^ 2
  let R := Real.sqrt ((n : ℝ) + 1)
  have hC : 0 ≤ C := sq_nonneg _
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR₂ : R ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS : R ≤ 2 * Real.sqrt n := by
    have h := Real.sqrt_le_sqrt (show (n : ℝ) + 1 ≤ 4 * n by
      have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith only [h₁])
    refine h.trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  obtain ⟨hF, hD⟩ := hermiteFunction_sq_bounds_of_sq_le n (show x ^ 2 ≤ ((n : ℝ) + 1) / 2 by linarith only [hx])
  have hBound : (2 * (n : ℝ) - x ^ 2) * hermiteFunction n x ^ 2 ≤ 16 * C * R := by
    calc
      _ ≤ (2 * ((n : ℝ) + 1)) * (8 * C / R) := mul_le_mul
        (by linarith only [sq_nonneg x]) hF (sq_nonneg _) (by positivity)
      _ = _ := by rw [← hR₂]; field_simp [hR.ne']; ring
  rw [hermiteProjectionDiagonal_eq_hermiteFunction_energy hn]
  nlinarith only [hD, hBound, mul_le_mul_of_nonneg_left hS hC]

private theorem hermiteProjectionDiagonal_nonneg_bulk (n : ℕ) (x : ℝ) : 0 ≤ hermiteProjectionDiagonal n x := by
  change 0 ≤ ∑ i ∈ Finset.range n, hermiteFunction i x * hermiteFunction i x
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- A cut in the fixed central oscillator window has logarithmic count variance. -/
theorem exists_trace_hermiteRestrictionGram_Iio_bulk_variance_le : ∃ C ≥ 0,
    ∀ n : ℕ, 4 ≤ n → ∀ a : ℝ, |a| ≤ Real.sqrt (2 * (n : ℝ) + 1) / 4 →
      let A := hermiteRestrictionGram n (Iio a)
      (A * (1 - A)).trace ≤ C * (1 + (Nat.log 2 n : ℝ)) := by
  let C := hermiteFunction 0 0 ^ 2
  let B := (20 * C) ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  have hB : 0 ≤ B := sq_nonneg _
  refine ⟨5 * B + 33, by positivity, ?_⟩
  intro n hn a ha A
  let ρ := Real.sqrt (n : ℝ)
  let d := ρ / 4
  let u := ρ⁻¹
  let m := Nat.log 2 n + 1
  have hn' : 0 < n := by omega
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  have hN₄ : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hN
  have hρsq : ρ ^ 2 = (n : ℝ) := Real.sq_sqrt hN.le
  have hd : 0 < d := by unfold d; positivity
  have hu : 0 < u := inv_pos.mpr hρ
  have hA : |a| ≤ 3 * ρ / 8 := by
    refine ha.trans ?_
    have hS : Real.sqrt (2 * (n : ℝ) + 1) ≤ (3 / 2) * ρ := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity), mul_pow, hρsq]
      linarith only [hN₄]
    linarith only [hS]
  have hBand (x : ℝ) (hx : x ∈ Icc (a - d) (a + d)) : x ^ 2 ≤ (n : ℝ) / 2 := by
    have hAbs₁ : |x - a| ≤ d := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    have hAbs₂ : |x| ≤ (5 / 8 : ℝ) * ρ := by
      rw [show x = (x - a) + a by ring]
      refine (abs_add_le _ _).trans (by unfold d at hAbs₁; linarith only [hAbs₁, hA])
    have h := pow_le_pow_left₀ (abs_nonneg _) hAbs₂ 2
    rw [sq_abs, mul_pow, hρsq] at h
    linarith only [h, hN]
  have hWidth : 2 * d ≤ (2 : ℝ) ^ m * u := by
    have hPowNat : n ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    have hPow : (n : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hPowNat
    unfold u
    rw [← div_eq_mul_inv, le_div_iff₀ hρ]
    unfold d
    nlinarith only [hPow, hρsq, hN]
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let shift := (Homeomorph.addRight ((-a, -a) : ℝ × ℝ)).toMeasurableEquiv
  have hShift : MeasurePreserving shift μ μ := measurePreserving_plane_add_diagonal (-a)
  let E := oppositeSquareEnvelope B u m ∘ shift
  let J := hermiteUnweightedEdgeEnvelope n
  let S : Set (ℝ × ℝ) := Iio a ×ˢ Ici a
  have hS : MeasurableSet S := measurableSet_Iio.prod measurableSet_Ici
  have hE : Integrable E μ := (hShift.integrable_comp_emb shift.measurableEmbedding).mpr
    (integrable_oppositeSquareEnvelope B hu m)
  have hJ : Integrable J μ := integrable_hermiteUnweightedEdgeEnvelope n
  have hpE (z : ℝ × ℝ) : 0 ≤ E z := oppositeSquareEnvelope_nonneg hB u m _
  have hpJ (z : ℝ × ℝ) : 0 ≤ J z := by unfold J hermiteUnweightedEdgeEnvelope; positivity
  have hPoint (z : ℝ × ℝ) : S.indicator (fun z => hermiteProjectionKernel n z.1 z.2 ^ 2) z ≤ E z + J z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have hx : z.1 ≤ a := hz.1.le
      have hy : a ≤ z.2 := hz.2
      by_cases hLocal : a - d ≤ z.1 ∧ z.2 ≤ a + d
      · have hx' := hBand z.1 ⟨hLocal.1, by linarith only [hx, hd]⟩
        have hy' := hBand z.2 ⟨by linarith only [hy, hd], hLocal.2⟩
        have hSX : (shift z).1 = z.1 - a := by change z.1 + -a = _; ring
        have hSY : (shift z).2 = z.2 - a := by change z.2 + -a = _; ring
        have hSD : (shift z).2 - (shift z).1 = z.2 - z.1 := by rw [hSX, hSY]; ring
        have hDist : (shift z).2 - (shift z).1 ≤ (2 : ℝ) ^ m * u := by
          rw [hSD]
          exact (show z.2 - z.1 ≤ 2 * d by linarith only [hLocal.1, hLocal.2]).trans hWidth
        refine le_trans ?_ (le_add_of_nonneg_right (hpJ z))
        apply le_oppositeSquareEnvelope_of_dist hB hu
          (by rw [hSX]; linarith only [hx]) (by rw [hSY]; linarith only [hy]) hDist
        · intro _
          refine (hermiteProjectionKernel_sq_le_diagonal_mul n z.1 z.2).trans ?_
          have h := mul_le_mul (hermiteProjectionDiagonal_bound_central hn' hx')
            (hermiteProjectionDiagonal_bound_central hn' hy') (hermiteProjectionDiagonal_nonneg_bulk _ _) (by positivity)
          refine h.trans_eq ?_
          unfold u B C
          rw [inv_pow, div_inv_eq_mul]
          ring
        · intro hAway
          have hBound := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_mul_hermiteProjectionKernel_le hn' hx' hy') 2
          rw [hSD] at hAway ⊢
          rw [sq_abs, mul_pow, show (z.1 - z.2) ^ 2 = (z.2 - z.1) ^ 2 by ring, mul_comm] at hBound
          exact (le_div_iff₀ (pow_pos (hu.trans hAway) 2)).mpr (hBound.trans (by
            unfold B
            apply pow_le_pow_left₀ (by positivity)
            linarith only [hC]))
      · have hSep : d ≤ |z.1 - z.2| := by
          rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
          rcases not_and_or.mp hLocal with h₁ | h₂
          · linarith only [lt_of_not_ge h₁, hy]
          · linarith only [lt_of_not_ge h₂, hx]
        have hK := hermiteProjectionKernel_sq_le_far_quarter hn' hSep
        have hK' : hermiteProjectionKernel n z.1 z.2 ^ 2 ≤ J z :=
          hK.trans (le_add_of_nonneg_right (by positivity))
        exact hK'.trans (le_add_of_nonneg_left (hpE z))
    · rw [indicator_of_notMem hz]
      exact add_nonneg (hpE z) (hpJ z)
  have hEval : (∫ z, E z ∂μ) = B * (1 + 4 * (m : ℝ)) := by
    change (∫ z, oppositeSquareEnvelope B u m (shift z) ∂μ) = _
    rw [hShift.integral_comp', integral_oppositeSquareEnvelope B hu m]
  change (hermiteRestrictionGram n (Iio a) * (1 - hermiteRestrictionGram n (Iio a))).trace ≤ _
  rw [trace_hermiteRestrictionGram_variance_eq_cross n measurableSet_Iio, compl_Iio, Measure.prod_restrict]
  change (∫ z in S, hermiteProjectionKernel n z.1 z.2 ^ 2 ∂μ) ≤ _
  rw [← integral_indicator hS]
  have h := integral_mono ((integrable_hermiteProjectionKernel_sq n).indicator hS) (hE.add hJ) hPoint
  change _ ≤ ∫ z, E z + J z ∂μ at h
  rw [integral_add hE hJ, hEval, show (∫ z, J z ∂μ) = 33 from integral_hermiteUnweightedEdgeEnvelope n] at h
  refine h.trans ?_
  unfold m
  push_cast
  nlinarith only [mul_nonneg hB (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)), Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]

end LevyProbe
