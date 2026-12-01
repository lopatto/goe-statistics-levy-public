module

public import Gaussian.GOEGUECountVariance
public import Gaussian.GOEHermiteCrossBoundary
import Gaussian.GOEDyadicSquareEnvelope
import Mathlib.Data.Nat.Log
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-! The logarithmic variance bound for the number of negative unitary eigenvalues. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set TauCeti
open scoped BigOperators

namespace LevyProbe

private theorem integral_hermiteFunction_square (n : ℕ) : (∫ x, hermiteFunction n x ^ 2) = 1 := by
  simp [pow_two, integral_hermiteFunction_mul_hermiteFunction]

private def hermiteCrossBoundaryTail (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  4 * (hermiteFunction n z.1 ^ 2 * hermiteFunction (n - 1) z.2 ^ 2 +
    hermiteFunction (n - 1) z.1 ^ 2 * hermiteFunction n z.2 ^ 2)

private theorem hermiteCrossBoundaryTail_nonneg (n : ℕ) (z : ℝ × ℝ) :
    0 ≤ hermiteCrossBoundaryTail n z := by unfold hermiteCrossBoundaryTail; positivity

private theorem integrable_hermiteCrossBoundaryTail (n : ℕ) :
    Integrable (hermiteCrossBoundaryTail n) ((volume : Measure ℝ).prod volume) := by
  have h (j : ℕ) : Integrable (fun x => hermiteFunction j x ^ 2) := by
    simpa only [pow_two] using integrable_hermiteFunction_mul j j
  exact (((h n).mul_prod (h (n - 1))).add ((h (n - 1)).mul_prod (h n))).const_mul 4

private theorem integral_hermiteCrossBoundaryTail (n : ℕ) :
    (∫ z, hermiteCrossBoundaryTail n z ∂((volume : Measure ℝ).prod volume)) = 8 := by
  have h (j : ℕ) : Integrable (fun x => hermiteFunction j x ^ 2) := by
    simpa only [pow_two] using integrable_hermiteFunction_mul j j
  unfold hermiteCrossBoundaryTail
  rw [integral_const_mul, integral_add ((h n).mul_prod (h (n - 1))) ((h (n - 1)).mul_prod (h n)),
    integral_prod_mul (fun x => hermiteFunction n x ^ 2) (fun x => hermiteFunction (n - 1) x ^ 2),
    integral_prod_mul (fun x => hermiteFunction (n - 1) x ^ 2) (fun x => hermiteFunction n x ^ 2)]
  norm_num [integral_hermiteFunction_square]

/-- The squared kernel across the zero cut has at most logarithmic mass. -/
theorem trace_hermiteRestrictionGram_Iio_zero_variance_le (n : ℕ) (hn : 4 ≤ n) :
    let A := hermiteRestrictionGram n (Iio 0)
    (A * (1 - A)).trace ≤
      (16 * hermiteFunction 0 0 ^ 2) ^ 2 * (1 + 4 * (Nat.log 2 n + 1 : ℕ)) + 8 := by
  let ρ := Real.sqrt (n : ℝ)
  let q := ρ⁻¹
  let R := ρ / 2
  let L := Nat.log 2 n + 1
  let C := 16 * hermiteFunction 0 0 ^ 2
  let B := C ^ 2
  let S : Set (ℝ × ℝ) := Iio 0 ×ˢ Ici 0
  have hn' : 0 < n := by omega
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn')
  have hρsq : ρ ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hρ₂ : 2 ≤ ρ := by
    have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [hρsq, h, hρ, sq_nonneg (ρ - 2)]
  have hq : 0 < q := inv_pos.mpr hρ
  have hq₂ : q ≤ 1 / 2 := by
    change ρ⁻¹ ≤ 1 / 2
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hρ₂
  have hρq : ρ ≤ (2 : ℝ) ^ L * q := by
    have hPow : n ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    have hPow' : (n : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hPow
    rw [show q = ρ⁻¹ by rfl, ← div_eq_mul_inv, le_div_iff₀ hρ]
    simpa only [← pow_two, hρsq] using hPow'
  have hCentral (z : ℝ × ℝ) (hS : z ∈ S) (hSq : z ∈ oppositeSquare R) :
      hermiteProjectionKernel n z.1 z.2 ^ 2 ≤ oppositeSquareEnvelope B q L z := by
    have hx : z.1 ≤ 0 := hS.1.le
    have hy : 0 ≤ z.2 := hS.2
    have hxl : -R ≤ z.1 := hSq.1.1
    have hyu : z.2 ≤ R := hSq.2.2
    have hDist : z.2 - z.1 ≤ (2 : ℝ) ^ L * q := by
      refine (show z.2 - z.1 ≤ ρ by dsimp [R] at hxl hyu; linarith only [hxl, hyu]).trans hρq
    apply le_oppositeSquareEnvelope_of_dist (sq_nonneg C) hq hx hy hDist
    · intro hNear
      have hx' : |z.1| ≤ 1 / 2 := by rw [abs_of_nonpos hx]; linarith only [hNear, hq₂, hy]
      have hy' : |z.2| ≤ 1 / 2 := by rw [abs_of_nonneg hy]; linarith only [hNear, hq₂, hx]
      have h := abs_hermiteProjectionKernel_le n hx' hy'
      have hPow := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hPow
      change hermiteProjectionKernel n z.1 z.2 ^ 2 ≤ _ at hPow
      refine hPow.trans_eq ?_
      change (C * ρ) ^ 2 = B / q ^ 2
      rw [mul_pow, show B = C ^ 2 by rfl, show q = ρ⁻¹ by rfl, inv_pow, div_inv_eq_mul]
    · intro hAway
      have hxAbs : |z.1| ≤ R := by rwa [abs_of_nonpos hx, neg_le]
      have hyAbs : |z.2| ≤ R := by rwa [abs_of_nonneg hy]
      have hx' : z.1 ^ 2 ≤ (n : ℝ) / 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hxAbs 2
        rw [sq_abs] at h
        dsimp [R] at h
        rw [div_pow, hρsq] at h
        linarith only [h, Nat.cast_nonneg (α := ℝ) n]
      have hy' : z.2 ^ 2 ≤ (n : ℝ) / 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hyAbs 2
        rw [sq_abs] at h
        dsimp [R] at h
        rw [div_pow, hρsq] at h
        linarith only [h, Nat.cast_nonneg (α := ℝ) n]
      have h := abs_sub_mul_hermiteProjectionKernel_le hn' hx' hy'
      have hPow := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow, show (z.1 - z.2) ^ 2 = (z.2 - z.1) ^ 2 by ring, mul_comm] at hPow
      exact (le_div_iff₀ (pow_pos (hq.trans hAway) 2)).mpr hPow
  have hPoint (z : ℝ × ℝ) :
      S.indicator (fun z => hermiteProjectionKernel n z.1 z.2 ^ 2) z ≤
        oppositeSquareEnvelope B q L z + hermiteCrossBoundaryTail n z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      by_cases hSq : z ∈ oppositeSquare R
      · exact (hCentral z hz hSq).trans (le_add_of_nonneg_right (hermiteCrossBoundaryTail_nonneg n z))
      · have hx : z.1 ≤ 0 := hz.1.le
        have hy : 0 ≤ z.2 := hz.2
        have hDist : R ≤ |z.1 - z.2| := by
          rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
          by_contra! hlt
          apply hSq
          exact ⟨⟨by linarith only [hlt, hy], hx⟩, hy, by linarith only [hlt, hx]⟩
        exact (hermiteProjectionKernel_sq_le_far hn' hDist).trans
          (le_add_of_nonneg_left (oppositeSquareEnvelope_nonneg (sq_nonneg C) q L z))
    · rw [indicator_of_notMem hz]
      exact add_nonneg (oppositeSquareEnvelope_nonneg (sq_nonneg C) q L z)
        (hermiteCrossBoundaryTail_nonneg n z)
  have hSmeas : MeasurableSet S := measurableSet_Iio.prod measurableSet_Ici
  have hK := (integrable_hermiteProjectionKernel_sq n).indicator hSmeas
  have hE := integrable_oppositeSquareEnvelope B hq L
  have hT := integrable_hermiteCrossBoundaryTail n
  intro A
  change (hermiteRestrictionGram n (Iio 0) * (1 - hermiteRestrictionGram n (Iio 0))).trace ≤ _
  rw [trace_hermiteRestrictionGram_variance_eq_cross n measurableSet_Iio, compl_Iio, Measure.prod_restrict]
  change (∫ z, hermiteProjectionKernel n z.1 z.2 ^ 2 ∂(((volume : Measure ℝ).prod volume).restrict S)) ≤ _
  rw [← integral_indicator hSmeas]
  have h := integral_mono hK (hE.add hT) hPoint
  change _ ≤ ∫ z, oppositeSquareEnvelope B q L z + hermiteCrossBoundaryTail n z
    ∂((volume : Measure ℝ).prod volume) at h
  rw [integral_add hE hT, integral_oppositeSquareEnvelope B hq L, integral_hermiteCrossBoundaryTail] at h
  exact h

end LevyProbe
