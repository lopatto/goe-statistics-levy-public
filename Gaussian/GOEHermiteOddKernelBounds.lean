module

public import Gaussian.GOEHermiteOddKernel
public import Gaussian.GOEHermiteOddPrimitive
import Gaussian.GOEHermiteProjectionTranslation
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-! Uniform central-window control of the difference between the odd
Hermite kernel and the preceding even kernel. -/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped BigOperators

namespace LevyProbe

private theorem integral_hermiteFunction_pos_of_even {p : ℕ} (hp : Even p) :
    0 < ∫ x, hermiteFunction p x := by
  obtain ⟨m, hm⟩ := hp
  have he : p = 2 * m := by omega
  rw [he]
  exact integral_hermiteFunction_even_pos m

private theorem abs_hermiteFunction_div_integral_le {p : ℕ} (hp : Even p)
    {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |hermiteFunction p x| / (∫ z, hermiteFunction p z) ≤
      4 * |hermiteFunction 0 0| / (∫ z, hermiteFunction 0 z) := by
  let T := ∫ z, hermiteFunction p z
  let T₀ := ∫ z, hermiteFunction 0 z
  let C := hermiteFunction 0 0 ^ 2
  let R := Real.sqrt ((p : ℝ) + 1)
  let R' := Real.sqrt (2 * (p : ℝ) + 1)
  have hT := integral_hermiteFunction_pos_of_even hp
  have hT₀ : 0 < T₀ := by simpa [T₀] using integral_hermiteFunction_even_pos 0
  have hR : 0 < R := by unfold R; positivity
  have hR' : 0 ≤ R' := Real.sqrt_nonneg _
  have h4 : T₀ ^ 4 ≤ (2 * (p : ℝ) + 1) * T ^ 4 := by
    obtain ⟨m, hm⟩ := hp
    have he : p = 2 * m := by omega
    dsimp only [T₀, T]
    rw [he, show 2 * ((2 * m : ℕ) : ℝ) + 1 = 4 * (m : ℝ) + 1 by push_cast; ring]
    exact integral_hermiteFunction_even_four_lower m
  have hT₂ : T₀ ^ 2 ≤ R' * T ^ 2 := by
    apply (sq_le_sq₀ (sq_nonneg _) (mul_nonneg hR' (sq_nonneg _))).mp
    rw [mul_pow, show R' ^ 2 = 2 * (p : ℝ) + 1 from Real.sq_sqrt (by positivity)]
    simpa only [← pow_mul] using h4
  have hR₂ : R' ≤ 2 * R := by
    apply (sq_le_sq₀ hR' (by positivity)).mp
    rw [mul_pow, show R ^ 2 = (p : ℝ) + 1 from Real.sq_sqrt (by positivity),
      show R' ^ 2 = 2 * (p : ℝ) + 1 from Real.sq_sqrt (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) p]
  have hProduct : hermiteFunction p x ^ 2 * T₀ ^ 2 ≤ 16 * C * T ^ 2 := by
    calc
      _ ≤ (8 * C / R) * (R' * T ^ 2) :=
        mul_le_mul (hermiteFunction_local_sq_bounds p hx).1 hT₂ (sq_nonneg _) (by positivity)
      _ ≤ (8 * C / R) * ((2 * R) * T ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR₂ (sq_nonneg _)) (by positivity)
      _ = _ := by field_simp [hR.ne']; ring
  change |hermiteFunction p x| / T ≤ 4 * |hermiteFunction 0 0| / T₀
  apply (div_le_div_iff₀ hT hT₀).2
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) hT₀.le) (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
  dsimp only [C] at hProduct
  linarith only [hProduct, mul_nonneg (sq_nonneg (hermiteFunction 0 0)) (sq_nonneg T)]

private theorem abs_le_half_of_mem_uIcc {x y z : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2)
    (hz : z ∈ uIcc x y) : |z| ≤ 1 / 2 := by
  rcases abs_le.mp hx with ⟨hxl, hxu⟩
  rcases abs_le.mp hy with ⟨hyl, hyu⟩
  exact abs_le.mpr ⟨(le_min hxl hyl).trans hz.1, hz.2.trans (max_le hxu hyu)⟩

private theorem abs_oddRankCorrection_le {p : ℕ} (hp : Even p) {x y : ℝ}
    (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |hermiteFunction p x * (Real.sqrt ((p : ℝ) / 2) * hermiteSignPrimitive (p - 1) y +
        (∫ z, hermiteFunction p z)⁻¹)| ≤
      (4 * |hermiteFunction 0 0| / (∫ z, hermiteFunction 0 z)) *
        ((∫ z, hermiteFunction 0 z) * hermiteFunction 0 0 + 1) +
      (8 * hermiteFunction 0 0 ^ 2) * |y| := by
  let T := ∫ z, hermiteFunction p z
  let T₀ := ∫ z, hermiteFunction 0 z
  let B := T₀ * hermiteFunction 0 0
  let C := 8 * hermiteFunction 0 0 ^ 2
  let c := Real.sqrt ((p : ℝ) / 2)
  let f := hermiteFunction p x
  let v := hermiteSignPrimitive (p - 1)
  have hT : 0 < T := integral_hermiteFunction_pos_of_even hp
  have hT₀ : 0 < T₀ := by simpa [T₀] using integral_hermiteFunction_even_pos 0
  have hB : 0 ≤ B := mul_nonneg hT₀.le (by rw [hermiteFunction_zero]; positivity)
  have h0 : |f * (c * v 0 + T⁻¹)| ≤ (|f| / T) * (B + 1) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)).trans ?_
    rw [abs_inv, abs_of_pos hT]
    have hBase : |c * v 0| ≤ B / T := abs_scaled_hermiteSignPrimitive_prev_zero_le hp
    calc
      _ ≤ |f| * (B / T + T⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add hBase le_rfl) (abs_nonneg _)
      _ = _ := by ring
  have hIntegral : |f * c * (v y - v 0)| ≤ C * |y| := by
    change |f * c * (goeSignPrimitive (hermiteFunction (p - 1)) y -
      goeSignPrimitive (hermiteFunction (p - 1)) 0)| ≤ _
    rw [goeSignPrimitive_sub_eq_intervalIntegral (integrable_hermiteFunction _), ← intervalIntegral.integral_const_mul]
    simpa only [Real.norm_eq_abs, sub_zero] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y) (C := C)
      (f := fun z => f * c * hermiteFunction (p - 1) z) (fun z hz => by
        rw [Real.norm_eq_abs, mul_comm f c, mul_assoc]
        exact abs_scaled_hermiteProduct_le (n := p) (by omega) (by omega) hx
          (abs_le_half_of_mem_uIcc (by norm_num) hy (uIoc_subset_uIcc hz)))
  change |f * (c * v y + T⁻¹)| ≤ (4 * |hermiteFunction 0 0| / T₀) * (B + 1) + C * |y|
  rw [show f * (c * v y + T⁻¹) = f * (c * v 0 + T⁻¹) + f * c * (v y - v 0) by ring]
  refine (abs_add_le _ _).trans (add_le_add (h0.trans ?_) hIntegral)
  exact mul_le_mul_of_nonneg_right (abs_hermiteFunction_div_integral_le hp hx) (by positivity)

/-- `universalityperturbation2`: the raw odd-minus-even scalar and derivative
corrections are uniformly bounded, and the integrated correction is bounded
by the coordinate separation in the central window. -/
theorem exists_abs_goeOddHermiteBlocks_sub_even_le :
    ∃ C ≥ 0, ∀ {p : ℕ}, Even p → ∀ {x y : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
      |goeOddHermiteS p x y - goeHermiteS p x y| ≤ C ∧
      |goeOddHermiteSD p x y - goeHermiteSD p x y| ≤ C ∧
      |goeOddHermiteIS p x y - goeHermiteIS p x y| ≤ C * |x - y| := by
  let T₀ := ∫ z, hermiteFunction 0 z
  let B := T₀ * hermiteFunction 0 0
  let R := 4 * |hermiteFunction 0 0| / T₀
  let D := 8 * hermiteFunction 0 0 ^ 2
  let C := max (R * (B + 1) + D) (2 * D)
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 0 ≤ C := (show 0 ≤ 2 * D by positivity).trans (le_max_right _ _)
  have hS {p : ℕ} (hp : Even p) {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
      |goeOddHermiteS p x y - goeHermiteS p x y| ≤ C := by
    let c := Real.sqrt ((p : ℝ) / 2)
    let U := hermiteFunction p x * (c * hermiteSignPrimitive (p - 1) y + (∫ z, hermiteFunction p z)⁻¹)
    let V := c * hermiteFunction (p - 1) x * hermitePrimitive p y
    have hU : |U| ≤ R * (B + 1) + D * |y| := abs_oddRankCorrection_le hp hx hy
    have hV : |V| ≤ D * |y| := abs_hermiteS_correction_le hx hy
    rw [show goeOddHermiteS p x y - goeHermiteS p x y = U - V by
      unfold goeOddHermiteS goeHermiteS U V c
      ring]
    refine (abs_sub _ _).trans ((add_le_add hU hV).trans ?_)
    apply le_trans _ (le_max_left _ _)
    have hDy := mul_le_mul_of_nonneg_left hy hD
    linarith only [hDy]
  refine ⟨C, hC, fun {p} hp {x y} hx hy => ⟨hS hp hx hy, ?_, ?_⟩⟩
  · let c := Real.sqrt ((p : ℝ) / 2)
    let U := c * (hermiteFunction p x * hermiteFunction (p - 1) y)
    let V := c * (hermiteFunction (p - 1) x * hermiteFunction p y)
    have hU : |U| ≤ D := abs_scaled_hermiteProduct_le (n := p) (by omega) (by omega) hx hy
    have hV : |V| ≤ D := abs_scaled_hermiteProduct_le (n := p) (by omega) (by omega) hx hy
    rw [show goeOddHermiteSD p x y - goeHermiteSD p x y = V - U by
      unfold goeOddHermiteSD goeHermiteSD U V c
      ring]
    exact (abs_sub V U).trans ((add_le_add hV hU).trans ((le_of_eq (by ring)).trans (le_max_right _ _)))
  · have hc : Continuous (fun t => goeHermiteS p t y) := by
      unfold goeHermiteS
      exact (continuous_finsetSum _ (fun j _ => (continuous_hermiteFunction j).mul continuous_const)).add
        ((continuous_const.mul (continuous_hermiteFunction (p - 1))).mul continuous_const)
    rw [goeOddHermiteIS, goeHermiteIS, ← intervalIntegral.integral_sub
      ((continuous_goeOddHermiteS_left p y).intervalIntegrable y x) (hc.intervalIntegrable y x)]
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := C)
      (f := fun t => goeOddHermiteS p t y - goeHermiteS p t y)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact hS hp (abs_le_half_of_mem_uIcc hy hx (uIoc_subset_uIcc ht)) hy)

/-- Uniform raw bounds for the odd scalar, derivative and integrated blocks
at their respective oscillator scales. -/
theorem exists_abs_goeOddHermiteBlocks_le :
    ∃ C ≥ 0, ∀ {p : ℕ}, Even p → ∀ {x y : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
      |goeOddHermiteS p x y| ≤ C * Real.sqrt ((p : ℝ) + 1) ∧
      |goeOddHermiteSD p x y| ≤ C * ((p : ℝ) + 1) ∧
      |goeOddHermiteIS p x y| ≤ C * Real.sqrt ((p : ℝ) + 1) * |x - y| := by
  obtain ⟨D, hD, hDiff⟩ := exists_abs_goeOddHermiteBlocks_sub_even_le
  let B := hermiteFunction 0 0 ^ 2
  let C := D + 34 * B
  have hB : 0 ≤ B := sq_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  have hS {p : ℕ} (hp : Even p) {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
      |goeOddHermiteS p x y| ≤ C * Real.sqrt ((p : ℝ) + 1) := by
    let R := Real.sqrt ((p : ℝ) + 1)
    have hR : 1 ≤ R := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
        (show 1 ≤ (p : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) p])
    have h₁ : |goeOddHermiteS p x y| - |goeHermiteS p x y| ≤ D :=
      (abs_sub_abs_le_abs_sub _ _).trans (hDiff hp hx hy).1
    have h₂ : |goeHermiteS p x y| ≤ (20 * B) * Real.sqrt (p : ℝ) := abs_goeHermiteS_le p hx hy
    have h₃ : Real.sqrt (p : ℝ) ≤ R := Real.sqrt_le_sqrt (by linarith)
    change |goeOddHermiteS p x y| ≤ C * R
    calc
      _ ≤ (20 * B) * Real.sqrt (p : ℝ) + D := by linarith only [h₁, h₂]
      _ ≤ (20 * B) * R + D * R := add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity))
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR hD)
      _ ≤ _ := by unfold C; nlinarith only [mul_nonneg hB (zero_le_one.trans hR)]
  refine ⟨C, hC, fun {p} hp {x y} hx hy => ⟨hS hp hx hy, ?_, ?_⟩⟩
  · have h₁ : |goeOddHermiteSD p x y| - |goeHermiteSD p x y| ≤ D :=
      (abs_sub_abs_le_abs_sub _ _).trans (hDiff hp hx hy).2.1
    have h₂ : |goeHermiteSD p x y| ≤ (14 * B) * (p : ℝ) := by
      rcases Nat.eq_zero_or_pos p with h | h
      · simp [h, goeHermiteSD]
      · exact abs_goeHermiteSD_le h hx hy
    have hP : 1 ≤ (p : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) p]
    calc
      _ ≤ (14 * B) * (p : ℝ) + D := by linarith only [h₁, h₂]
      _ ≤ (14 * B) * ((p : ℝ) + 1) + D * ((p : ℝ) + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hP hD)
      _ ≤ _ := by unfold C; nlinarith only [mul_nonneg hB (zero_le_one.trans hP)]
  · unfold goeOddHermiteIS
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
      (C := C * Real.sqrt ((p : ℝ) + 1)) (f := fun z => goeOddHermiteS p z y)
      (fun z hz => by
        rw [Real.norm_eq_abs]
        exact hS hp (abs_le_half_of_mem_uIcc hy hx (uIoc_subset_uIcc hz)) hy)

end LevyProbe
