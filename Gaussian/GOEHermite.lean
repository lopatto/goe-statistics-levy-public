module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Uniform central bounds on the Hermite functions used by the even GOE kernel. -/

@[expose] public section

noncomputable section

open Set TauCeti

namespace LevyProbe

private theorem hermiteFunction_center_sq_step (n : ℕ) :
    ((n : ℝ) + 2) * hermiteFunction (n + 2) 0 ^ 2 =
      ((n : ℝ) + 1) * hermiteFunction n 0 ^ 2 := by
  have ha := mul_add_deriv_hermiteFunction (n + 1) 0
  have hc := mul_sub_deriv_hermiteFunction (n + 1) 0
  simp only [zero_mul, zero_add, zero_sub, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at ha hc
  have heq : Real.sqrt (2 * ((n : ℝ) + 1)) * hermiteFunction n 0 =
      -(Real.sqrt (2 * ((n : ℝ) + 1 + 1)) * hermiteFunction (n + 2) 0) := by
    linarith only [ha, hc]
  have h := congrArg (fun z : ℝ => z ^ 2) heq
  rw [neg_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h
  nlinarith only [h]

/-- `universalityperturbation3`: the fourth power at the oscillator center decays as `1 / (n+1)`. -/
theorem hermiteFunction_center_pow_four_le (n : ℕ) :
    hermiteFunction n 0 ^ 4 * ((n : ℝ) + 1) ≤ hermiteFunction 0 0 ^ 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · norm_num
    rcases n with _ | n
    · norm_num [hermiteFunction_one]
    have hstep := hermiteFunction_center_sq_step n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hn₂ : 0 < (n : ℝ) + 2 := by positivity
    have h := ih n (by omega)
    simp only [Nat.cast_succ]
    have hsq : hermiteFunction (n + 2) 0 ^ 2 =
        ((n : ℝ) + 1) / ((n : ℝ) + 2) * hermiteFunction n 0 ^ 2 := by
      calc
        _ = (((n : ℝ) + 1) * hermiteFunction n 0 ^ 2) / ((n : ℝ) + 2) :=
          (eq_div_iff hn₂.ne').2 (by linarith only [hstep])
        _ = _ := by ring
    have hratio : (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ 2 * ((n : ℝ) + 1 + 1 + 1) ≤ (n : ℝ) + 1 := by
      rw [div_pow, div_mul_eq_mul_div]
      apply (div_le_iff₀ (sq_pos_of_pos hn₂)).2
      nlinarith [show 0 ≤ (n : ℝ) + 1 by positivity]
    calc
      _ = hermiteFunction n 0 ^ 4 *
          ((((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ 2 * ((n : ℝ) + 1 + 1 + 1)) := by
        rw [show hermiteFunction (n + 2) 0 ^ 4 = (hermiteFunction (n + 2) 0 ^ 2) ^ 2 by ring, hsq]
        ring
      _ ≤ hermiteFunction n 0 ^ 4 * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ _ := h

private theorem hermiteFunction_center_sq_le (n : ℕ) :
    hermiteFunction n 0 ^ 2 ≤ hermiteFunction 0 0 ^ 2 / Real.sqrt ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  apply (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp
  rw [div_pow, Real.sq_sqrt hn.le, le_div_iff₀ hn]
  simpa only [← pow_mul] using hermiteFunction_center_pow_four_le n

/-- `universalityperturbation3`: oscillator energy along a Hermite function. -/
def hermiteOscillatorEnergy (n : ℕ) (x : ℝ) : ℝ :=
  deriv (hermiteFunction n) x ^ 2 + (2 * (n : ℝ) + 1 - x ^ 2) * hermiteFunction n x ^ 2

private theorem hasDerivAt_hermiteOscillatorEnergy (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteOscillatorEnergy n) (-(2 * x * hermiteFunction n x ^ 2)) x := by
  have h₁ : HasDerivAt (hermiteFunction n) (deriv (hermiteFunction n) x) x :=
    (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt
  have h₂ := hasDerivAt_deriv_hermiteFunction n x
  have hcoef : HasDerivAt (fun t => 2 * (n : ℝ) + 1 - t ^ 2) (-2 * x) x := by
    convert (hasDerivAt_const x (2 * (n : ℝ) + 1)).sub ((hasDerivAt_id x).pow 2) using 1
    · rfl
    · norm_num
  convert (h₂.pow 2).add (hcoef.mul (h₁.pow 2)) using 1
  · rfl
  · norm_num [Pi.pow_apply]
    ring

/-- `universalityperturbation3`: the oscillator energy is largest at zero. -/
theorem hermiteOscillatorEnergy_le_center (n : ℕ) (x : ℝ) :
    hermiteOscillatorEnergy n x ≤ hermiteOscillatorEnergy n 0 := by
  have hf : Differentiable ℝ (hermiteOscillatorEnergy n) :=
    fun t => (hasDerivAt_hermiteOscillatorEnergy n t).differentiableAt
  rcases le_total 0 x with hx | hx
  · have ha : AntitoneOn (hermiteOscillatorEnergy n) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn hf.differentiableOn
        (fun t ht => by
          have ht₀ : 0 ≤ t := interior_subset ht
          rw [(hasDerivAt_hermiteOscillatorEnergy n t).deriv]
          exact neg_nonpos.mpr (by positivity))
    exact ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  · have ha : MonotoneOn (hermiteOscillatorEnergy n) (Iic 0) :=
      monotoneOn_of_deriv_nonneg (convex_Iic _) hf.continuous.continuousOn hf.differentiableOn
        (fun t ht => by
          have ht₀ : t ≤ 0 := interior_subset ht
          rw [(hasDerivAt_hermiteOscillatorEnergy n t).deriv]
          exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))
    exact ha (mem_Iic.mpr hx) (mem_Iic.mpr le_rfl) hx

private theorem hermiteOscillatorEnergy_center_bound (n : ℕ) :
    hermiteOscillatorEnergy n 0 ≤ 4 * hermiteFunction 0 0 ^ 2 * Real.sqrt ((n : ℝ) + 1) := by
  let C := hermiteFunction 0 0 ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn
  have hd := mul_sub_deriv_hermiteFunction n 0
  simp only [zero_mul, zero_sub] at hd
  have hd' := congrArg (fun z : ℝ => z ^ 2) hd
  change (-deriv (hermiteFunction n) 0) ^ 2 =
    (Real.sqrt (2 * ((n : ℝ) + 1)) * hermiteFunction (n + 1) 0) ^ 2 at hd'
  rw [neg_sq, mul_pow, Real.sq_sqrt (by positivity)] at hd'
  have hcoef : 2 * (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
  have hφ : hermiteFunction (n + 1) 0 ^ 2 ≤ C / Real.sqrt ((n : ℝ) + 1) := by
    refine (hermiteFunction_center_sq_le (n + 1)).trans (div_le_div_of_nonneg_left hC hs ?_)
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  unfold hermiteOscillatorEnergy
  rw [hd']
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  calc
    _ ≤ 2 * ((n : ℝ) + 1) * (C / Real.sqrt ((n : ℝ) + 1)) +
        2 * ((n : ℝ) + 1) * (C / Real.sqrt ((n : ℝ) + 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left hφ (by positivity))
        (mul_le_mul hcoef (hermiteFunction_center_sq_le n) (sq_nonneg _) (by positivity))
    _ = _ := by
      let S := Real.sqrt ((n : ℝ) + 1)
      have hS : S ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hn.le
      change 2 * ((n : ℝ) + 1) * (C / S) + 2 * ((n : ℝ) + 1) * (C / S) = 4 * C * S
      rw [← hS]
      field_simp [show S ≠ 0 from hs.ne']
      ring

/-- The oscillator energy controls a mode throughout its central region below the turning point. -/
theorem hermiteFunction_sq_bounds_of_sq_le (n : ℕ) {x : ℝ} (hx : x ^ 2 ≤ ((n : ℝ) + 1) / 2) :
    hermiteFunction n x ^ 2 ≤ 8 * hermiteFunction 0 0 ^ 2 / Real.sqrt ((n : ℝ) + 1) ∧
      deriv (hermiteFunction n) x ^ 2 ≤ 4 * hermiteFunction 0 0 ^ 2 * Real.sqrt ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn
  have hc : ((n : ℝ) + 1) / 2 ≤ 2 * (n : ℝ) + 1 - x ^ 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hE := (hermiteOscillatorEnergy_le_center n x).trans (hermiteOscillatorEnergy_center_bound n)
  have hpos : 0 ≤ 2 * (n : ℝ) + 1 - x ^ 2 := (by positivity : 0 ≤ ((n : ℝ) + 1) / 2).trans hc
  constructor
  · have hpart : (((n : ℝ) + 1) / 2) * hermiteFunction n x ^ 2 ≤ hermiteOscillatorEnergy n x :=
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
        (le_add_of_nonneg_left (sq_nonneg _))
    have hle := hpart.trans hE
    have hcoef : 0 < ((n : ℝ) + 1) / 2 := by positivity
    calc
      _ ≤ (4 * hermiteFunction 0 0 ^ 2 * Real.sqrt ((n : ℝ) + 1)) / (((n : ℝ) + 1) / 2) :=
        (le_div_iff₀ hcoef).2 (by simpa only [mul_comm] using hle)
      _ = _ := by
        let S := Real.sqrt ((n : ℝ) + 1)
        have hS : S ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hn.le
        change (4 * hermiteFunction 0 0 ^ 2 * S) / (((n : ℝ) + 1) / 2) = 8 * hermiteFunction 0 0 ^ 2 / S
        rw [← hS]
        field_simp [show S ≠ 0 from hs.ne']
        ring
  · exact (le_add_of_nonneg_right (mul_nonneg hpos (sq_nonneg _))).trans hE

/-- `universalityperturbation3`: explicit bounds on a fixed neighborhood of the GOE center. -/
theorem hermiteFunction_local_sq_bounds (n : ℕ) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    hermiteFunction n x ^ 2 ≤ 8 * hermiteFunction 0 0 ^ 2 / Real.sqrt ((n : ℝ) + 1) ∧
      deriv (hermiteFunction n) x ^ 2 ≤ 4 * hermiteFunction 0 0 ^ 2 * Real.sqrt ((n : ℝ) + 1) := by
  apply hermiteFunction_sq_bounds_of_sq_le n
  have hx₂ : x ^ 2 ≤ (1 / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx _
  linarith only [hx₂, Nat.cast_nonneg (α := ℝ) n]

end LevyProbe
