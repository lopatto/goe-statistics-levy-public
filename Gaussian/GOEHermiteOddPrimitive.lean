module

public import Gaussian.GOEHermiteIntegralLadder
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-! The odd sign primitive at zero follows from a bounded alternating
recurrence for the normalized half-line Hermite integrals. -/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti

namespace LevyProbe

/-- The signed two-step ladder for the even Hermite values at the origin. -/
theorem hermiteFunction_even_center_ladder (m : ℕ) :
    Real.sqrt ((2 * (m : ℝ) + 2) / 2) * hermiteFunction (2 * (m + 1)) 0 =
      -(Real.sqrt ((2 * (m : ℝ) + 1) / 2) * hermiteFunction (2 * m) 0) := by
  have h := mul_hermiteFunction (2 * m + 1) 0
  rw [zero_mul, show 2 * m + 1 - 1 = 2 * m by omega,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h
  push_cast at h
  rw [show 2 * (m : ℝ) + 1 + 1 = 2 * (m : ℝ) + 2 by ring] at h
  linarith only [h]

/-- At zero the sign primitive of an odd Hermite function is minus the
integral over the positive half-line. -/
theorem hermiteSignPrimitive_odd_zero (m : ℕ) :
    hermiteSignPrimitive (2 * m + 1) 0 = -(∫ x in Ioi (0 : ℝ), hermiteFunction (2 * m + 1) x) := by
  let f := hermiteFunction (2 * m + 1)
  have hf : Integrable f := integrable_hermiteFunction _
  have hOdd (x : ℝ) : f (-x) = -f x := by
    unfold f
    rw [hermiteFunction_neg, pow_add, pow_mul]
    norm_num
  have hReflect := integral_comp_neg_Iic 0 f
  simp_rw [hOdd, integral_neg, neg_zero] at hReflect
  have hSplit := integral_add_compl (μ := (volume : Measure ℝ)) (s := Iic 0) measurableSet_Iic hf
  rw [compl_Iic] at hSplit
  change goeSignPrimitive f 0 = _
  rw [goeSignPrimitive_eq_integral_Iic hf, ← hSplit]
  change (∫ x in Iic (0 : ℝ), f x) -
    (1 / 2) * ((∫ x in Iic (0 : ℝ), f x) + ∫ x in Ioi (0 : ℝ), f x) = -(∫ x in Ioi (0 : ℝ), f x)
  linarith only [hReflect]

private def goeHermiteCenterProduct (m : ℕ) : ℝ :=
  (∫ x, hermiteFunction (2 * m) x) * hermiteFunction (2 * m) 0

private def goeHermiteOddHalfLineProduct (m : ℕ) : ℝ :=
  (Real.sqrt ((2 * (m : ℝ) + 1) / 2) * ∫ x, hermiteFunction (2 * m) x) *
    (∫ x in Ioi (0 : ℝ), hermiteFunction (2 * m + 1) x)

private theorem goeHermiteCenterProduct_zero_nonneg : 0 ≤ goeHermiteCenterProduct 0 := by
  have hT : 0 < ∫ x, hermiteFunction 0 x := by simpa using integral_hermiteFunction_even_pos 0
  have hV : 0 ≤ hermiteFunction 0 0 := by rw [hermiteFunction_zero]; positivity
  simpa [goeHermiteCenterProduct] using mul_nonneg hT.le hV

private theorem goeHermiteCenterProduct_succ (m : ℕ) :
    goeHermiteCenterProduct (m + 1) =
      -(((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * goeHermiteCenterProduct m) := by
  let s := Real.sqrt ((2 * (m : ℝ) + 2) / 2)
  let c := Real.sqrt ((2 * (m : ℝ) + 1) / 2)
  have hIntegral := integral_hermiteFunction_even_ladder m
  have hCenter := hermiteFunction_even_center_ladder m
  have hScaled : s ^ 2 * goeHermiteCenterProduct (m + 1) = -(c ^ 2 * goeHermiteCenterProduct m) := by
    calc
      _ = (s * (∫ x, hermiteFunction (2 * (m + 1)) x)) *
          (s * hermiteFunction (2 * (m + 1)) 0) := by unfold goeHermiteCenterProduct; ring
      _ = _ := by
        dsimp only [s, c]
        rw [hIntegral, hCenter]
        unfold goeHermiteCenterProduct
        ring
  rw [show s ^ 2 = (2 * (m : ℝ) + 2) / 2 from Real.sq_sqrt (by positivity),
    show c ^ 2 = (2 * (m : ℝ) + 1) / 2 from Real.sq_sqrt (by positivity)] at hScaled
  rw [div_mul_eq_mul_div, ← neg_div]
  apply (eq_div_iff (show (2 * (m : ℝ) + 2) ≠ 0 by positivity)).2
  linarith only [hScaled]

private theorem goeHermiteOddHalfLineProduct_zero :
    goeHermiteOddHalfLineProduct 0 = goeHermiteCenterProduct 0 := by
  have h := integral_hermiteFunction_Ioi_zero_ladder 0
  simp only [Nat.cast_zero, zero_add, zero_div, Real.sqrt_zero, zero_mul] at h
  unfold goeHermiteOddHalfLineProduct goeHermiteCenterProduct
  simp only [Nat.cast_zero, mul_zero, zero_add]
  rw [mul_comm (Real.sqrt ((1 : ℝ) / 2)), mul_assoc, h]

private theorem goeHermiteOddHalfLineProduct_succ (m : ℕ) :
    goeHermiteOddHalfLineProduct (m + 1) =
      goeHermiteOddHalfLineProduct m + goeHermiteCenterProduct (m + 1) := by
  let s := Real.sqrt ((2 * (m : ℝ) + 2) / 2)
  let c := Real.sqrt ((2 * (m : ℝ) + 1) / 2)
  let c' := Real.sqrt ((2 * ((m + 1 : ℕ) : ℝ) + 1) / 2)
  let T (j : ℕ) := ∫ x, hermiteFunction (2 * j) x
  let A (j : ℕ) := ∫ x in Ioi (0 : ℝ), hermiteFunction (2 * j + 1) x
  let B (j : ℕ) := hermiteFunction (2 * j) 0
  have hHalf : c' * A (m + 1) = s * A m + B (m + 1) := by
    have h := integral_hermiteFunction_Ioi_zero_ladder (2 * (m + 1))
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at h
    change Real.sqrt ((((2 * (m + 1) : ℕ) : ℝ) + 1) / 2) * A (m + 1) =
      Real.sqrt (((2 * (m + 1) : ℕ) : ℝ) / 2) * A m + B (m + 1) at h
    have hs : s = Real.sqrt (((2 * (m + 1) : ℕ) : ℝ) / 2) := by
      unfold s
      congr 1
      push_cast
      ring
    rw [hs]
    simpa only [c', Nat.cast_mul, Nat.cast_ofNat] using h
  have hFull : s * T (m + 1) = c * T m := integral_hermiteFunction_even_ladder m
  change c' * T (m + 1) * A (m + 1) = c * T m * A m + T (m + 1) * B (m + 1)
  calc
    _ = T (m + 1) * (c' * A (m + 1)) := by ring
    _ = T (m + 1) * (s * A m + B (m + 1)) := by rw [hHalf]
    _ = (s * T (m + 1)) * A m + T (m + 1) * B (m + 1) := by ring
    _ = _ := by rw [hFull]

private theorem goeHermiteOddHalfLineProduct_mem_Icc (m : ℕ) :
    goeHermiteOddHalfLineProduct m ∈ Icc 0 (goeHermiteCenterProduct 0) ∧
      goeHermiteOddHalfLineProduct m - goeHermiteCenterProduct m ∈ Icc 0 (goeHermiteCenterProduct 0) := by
  induction m with
  | zero =>
    rw [goeHermiteOddHalfLineProduct_zero, sub_self]
    exact ⟨⟨goeHermiteCenterProduct_zero_nonneg, le_rfl⟩, ⟨le_rfl, goeHermiteCenterProduct_zero_nonneg⟩⟩
  | succ m hm =>
    let q := (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)
    let W := goeHermiteOddHalfLineProduct m
    let b := goeHermiteCenterProduct m
    let B := goeHermiteCenterProduct 0
    have hq₀ : 0 ≤ q := by unfold q; positivity
    have hq₁ : q ≤ 1 := by
      unfold q
      exact (div_le_one (by positivity)).2 (by linarith)
    have hEq : goeHermiteOddHalfLineProduct (m + 1) = (1 - q) * W + q * (W - b) := by
      rw [goeHermiteOddHalfLineProduct_succ, goeHermiteCenterProduct_succ]
      dsimp only [W, b, q]
      ring
    have hCon : (1 - q) * W + q * (W - b) ≤ B := by
      calc
        _ ≤ (1 - q) * B + q * B :=
          add_le_add (mul_le_mul_of_nonneg_left hm.1.2 (sub_nonneg.mpr hq₁))
            (mul_le_mul_of_nonneg_left hm.2.2 hq₀)
        _ = _ := by ring
    constructor
    · rw [hEq]
      exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hq₁) hm.1.1) (mul_nonneg hq₀ hm.2.1), hCon⟩
    · rw [goeHermiteOddHalfLineProduct_succ, add_sub_cancel_right]
      exact hm.1

/-- `universalityperturbation2`: the scaled odd primitive at the center
is controlled by the reciprocal normalization of the final even mode. -/
theorem abs_scaled_hermiteSignPrimitive_prev_zero_le {p : ℕ} (hp : Even p) :
    |Real.sqrt ((p : ℝ) / 2) * hermiteSignPrimitive (p - 1) 0| ≤
      ((∫ x, hermiteFunction 0 x) * hermiteFunction 0 0) / (∫ x, hermiteFunction p x) := by
  obtain ⟨m, hm⟩ := hp
  have he : p = 2 * m := by omega
  rw [he]
  cases m with
  | zero =>
    have hT : 0 < ∫ x, hermiteFunction 0 x := by simpa using integral_hermiteFunction_even_pos 0
    have hB := goeHermiteCenterProduct_zero_nonneg
    unfold goeHermiteCenterProduct at hB
    simp only [Nat.mul_zero] at hB
    simp only [Nat.mul_zero, Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul, abs_zero]
    exact div_nonneg hB hT.le
  | succ m =>
    let T := ∫ x, hermiteFunction (2 * (m + 1)) x
    have hT : 0 < T := integral_hermiteFunction_even_pos (m + 1)
    have hW := (goeHermiteOddHalfLineProduct_mem_Icc m).1
    have hPrev : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hPrev, hermiteSignPrimitive_odd_zero m]
    have hL : Real.sqrt (((2 * (m + 1) : ℕ) : ℝ) / 2) * T =
        Real.sqrt ((2 * (m : ℝ) + 1) / 2) * (∫ x, hermiteFunction (2 * m) x) := by
      rw [show ((2 * (m + 1) : ℕ) : ℝ) / 2 = (2 * (m : ℝ) + 2) / 2 by push_cast; ring]
      exact integral_hermiteFunction_even_ladder m
    have hEq : T * (Real.sqrt (((2 * (m + 1) : ℕ) : ℝ) / 2) *
        (-(∫ x in Ioi (0 : ℝ), hermiteFunction (2 * m + 1) x))) =
        -goeHermiteOddHalfLineProduct m := by
      rw [show T * (Real.sqrt (((2 * (m + 1) : ℕ) : ℝ) / 2) *
          (-(∫ x in Ioi (0 : ℝ), hermiteFunction (2 * m + 1) x))) =
          -((Real.sqrt (((2 * (m + 1) : ℕ) : ℝ) / 2) * T) *
            (∫ x in Ioi (0 : ℝ), hermiteFunction (2 * m + 1) x)) by ring,
        hL, goeHermiteOddHalfLineProduct]
    have hAbs := congrArg abs hEq
    rw [abs_mul, abs_of_pos hT, abs_neg, abs_of_nonneg hW.1] at hAbs
    apply (le_div_iff₀ hT).2
    rw [mul_comm, hAbs]
    exact hW.2

end LevyProbe
