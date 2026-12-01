module

public import Gaussian.GOEHermite
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The positive oscillator potential controls the Hermite mode down to
the turning scale via an exact modified energy inequality. -/

@[expose] public section

noncomputable section

open Filter Set TauCeti

namespace LevyProbe

/-- Positive oscillatory potential of the upper mode. -/
def hermiteModePotential (n : ℕ) (x : ℝ) : ℝ := 2 * (n : ℝ) + 1 - x ^ 2

private def hermiteWkbScale (n : ℕ) (x : ℝ) : ℝ := Real.sqrt (Real.sqrt (hermiteModePotential n x))

private def hermiteWkbCorrection (n : ℕ) (x : ℝ) : ℝ := -(x / (2 * hermiteModePotential n x))

private def hermiteWkbPosition (n : ℕ) (x : ℝ) : ℝ := hermiteWkbScale n x * hermiteFunction n x

private def hermiteWkbMomentum (n : ℕ) (x : ℝ) : ℝ :=
  (deriv (hermiteFunction n) x + hermiteWkbCorrection n x * hermiteFunction n x) / hermiteWkbScale n x

private def hermiteWkbVariation (n : ℕ) (x : ℝ) : ℝ :=
  (1 / (2 * hermiteModePotential n x) + 5 * x ^ 2 / (4 * hermiteModePotential n x ^ 2)) /
    Real.sqrt (hermiteModePotential n x)

private def hermiteWkbGrowth (n : ℕ) (x : ℝ) : ℝ := x / (2 * Real.sqrt (hermiteModePotential n x) ^ 3)

private def hermiteWkbGrowthDeriv (n : ℕ) (x : ℝ) : ℝ :=
  1 / (2 * Real.sqrt (hermiteModePotential n x) ^ 3) +
    3 * x ^ 2 / (2 * Real.sqrt (hermiteModePotential n x) ^ 5)

private def hermiteWkbEnergy (n : ℕ) (x : ℝ) : ℝ := hermiteWkbPosition n x ^ 2 + hermiteWkbMomentum n x ^ 2

private theorem hasDerivAt_hermiteModePotential (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteModePotential n) (-2 * x) x := by
  convert (hasDerivAt_const x (2 * (n : ℝ) + 1)).sub ((hasDerivAt_id x).pow 2) using 1
  · rfl
  · norm_num

private theorem hasDerivAt_sqrt_hermiteModePotential {n : ℕ} {x : ℝ} (hq : 0 < hermiteModePotential n x) :
    HasDerivAt (fun y => Real.sqrt (hermiteModePotential n y))
      (-(x / Real.sqrt (hermiteModePotential n x))) x := by
  have h := (hasDerivAt_hermiteModePotential n x).sqrt hq.ne'
  convert h using 1
  have hr := (Real.sqrt_pos.mpr hq).ne'
  field_simp [hr]

private theorem hasDerivAt_hermiteWkbScale {n : ℕ} {x : ℝ} (hq : 0 < hermiteModePotential n x) :
    HasDerivAt (hermiteWkbScale n) (hermiteWkbCorrection n x * hermiteWkbScale n x) x := by
  let q := hermiteModePotential n x
  let r := Real.sqrt q
  let R := Real.sqrt r
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hR : 0 < R := Real.sqrt_pos.mpr hr
  have hRsq : R ^ 2 = r := Real.sq_sqrt hr.le
  have hRfour : R ^ 4 = q := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hRsq, Real.sq_sqrt hq.le]
  have h := (hasDerivAt_sqrt_hermiteModePotential hq).sqrt hr.ne'
  convert h using 1
  · rfl
  · change -(x / (2 * q)) * R = -(x / r) / (2 * R)
    rw [← hRfour, ← hRsq]
    field_simp [hR.ne']

private theorem hasDerivAt_hermiteWkbCorrection {n : ℕ} {x : ℝ} (hq : 0 < hermiteModePotential n x) :
    HasDerivAt (hermiteWkbCorrection n)
      (-1 / (2 * hermiteModePotential n x) - x ^ 2 / hermiteModePotential n x ^ 2) x := by
  have h := ((hasDerivAt_id x).neg).div ((hasDerivAt_hermiteModePotential n x).const_mul 2)
    (mul_ne_zero (by norm_num) hq.ne')
  convert h using 1
  · funext y
    change -(y / (2 * hermiteModePotential n y)) = (-y) / (2 * hermiteModePotential n y)
    exact neg_div' _ _
  · simp only [id_eq, Pi.neg_apply]
    field_simp [hq.ne']

private theorem hasDerivAt_hermiteWkbPosition {n : ℕ} {x : ℝ} (hq : 0 < hermiteModePotential n x) :
    HasDerivAt (hermiteWkbPosition n)
      (Real.sqrt (hermiteModePotential n x) * hermiteWkbMomentum n x) x := by
  let r := Real.sqrt (hermiteModePotential n x)
  let R := hermiteWkbScale n x
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hR : 0 < R := Real.sqrt_pos.mpr hr
  have hRsq : R ^ 2 = r := Real.sq_sqrt hr.le
  have hF := (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt
  have h := (hasDerivAt_hermiteWkbScale hq).mul hF
  convert h using 1
  · rfl
  · change r * ((deriv (hermiteFunction n) x + hermiteWkbCorrection n x * hermiteFunction n x) / R) = _
    rw [← hRsq]
    field_simp [hR.ne']
    ring

private theorem hasDerivAt_hermiteWkbMomentum {n : ℕ} {x : ℝ} (hq : 0 < hermiteModePotential n x) :
    HasDerivAt (hermiteWkbMomentum n)
      (-(Real.sqrt (hermiteModePotential n x) * hermiteWkbPosition n x) -
        hermiteWkbVariation n x * hermiteWkbPosition n x) x := by
  let q := hermiteModePotential n x
  let r := Real.sqrt q
  let R := hermiteWkbScale n x
  let f := hermiteFunction n x
  let d := deriv (hermiteFunction n) x
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hR : 0 < R := Real.sqrt_pos.mpr hr
  have hRsq : R ^ 2 = r := Real.sq_sqrt hr.le
  have hRfour : R ^ 4 = q := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hRsq, Real.sq_sqrt hq.le]
  have hF := (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt
  have hD : HasDerivAt (deriv (hermiteFunction n)) (-(q * f)) x := by
    convert hasDerivAt_deriv_hermiteFunction n x using 1
    unfold q f hermiteModePotential
    ring
  have hP := hD.add ((hasDerivAt_hermiteWkbCorrection hq).mul hF)
  have h := hP.div (hasDerivAt_hermiteWkbScale hq) hR.ne'
  convert h using 1
  · rfl
  · change -(r * (R * f)) - ((1 / (2 * q) + 5 * x ^ 2 / (4 * q ^ 2)) / r) * (R * f) =
      ((-(q * f) + ((-1 / (2 * q) - x ^ 2 / q ^ 2) * f + -(x / (2 * q)) * d)) * R -
        (d + -(x / (2 * q)) * f) * (-(x / (2 * q)) * R)) / R ^ 2
    rw [← hRfour, ← hRsq]
    field_simp [hR.ne']
    ring

private theorem hasDerivAt_hermiteWkbGrowth {n : ℕ} {x : ℝ} (hq : 0 < hermiteModePotential n x) :
    HasDerivAt (hermiteWkbGrowth n) (hermiteWkbGrowthDeriv n x) x := by
  let r := Real.sqrt (hermiteModePotential n x)
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have h := (hasDerivAt_id x).div (((hasDerivAt_sqrt_hermiteModePotential hq).pow 3).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hr.ne'))
  convert h using 1
  · rfl
  · simp only [hermiteWkbGrowthDeriv, id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSubDiff]
    change 1 / (2 * r ^ 3) + 3 * x ^ 2 / (2 * r ^ 5) =
      (1 * (2 * r ^ 3) - x * (2 * (3 * r ^ 2 * -(x / r)))) / (2 * r ^ 3) ^ 2
    field_simp [hr.ne']
    ring

private theorem hermiteWkbVariation_le_growthDeriv {n : ℕ} {x : ℝ} (hq : 0 < hermiteModePotential n x) :
    hermiteWkbVariation n x ≤ hermiteWkbGrowthDeriv n x := by
  let r := Real.sqrt (hermiteModePotential n x)
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  change (1 / (2 * hermiteModePotential n x) + 5 * x ^ 2 / (4 * hermiteModePotential n x ^ 2)) / r ≤
    1 / (2 * r ^ 3) + 3 * x ^ 2 / (2 * r ^ 5)
  have hSq : r ^ 2 = hermiteModePotential n x := Real.sq_sqrt hq.le
  rw [← hSq]
  field_simp [hr.ne']
  nlinarith only [mul_nonneg (sq_nonneg x) (pow_nonneg hr.le 4)]

private theorem hasDerivAt_hermiteWkbEnergy {n : ℕ} {x : ℝ} (hq : 0 < hermiteModePotential n x) :
    HasDerivAt (hermiteWkbEnergy n)
      (-(2 * hermiteWkbVariation n x * hermiteWkbPosition n x * hermiteWkbMomentum n x)) x := by
  have h := ((hasDerivAt_hermiteWkbPosition hq).pow 2).add ((hasDerivAt_hermiteWkbMomentum hq).pow 2)
  convert h using 1
  · rfl
  · norm_num
    ring

private theorem deriv_hermiteWkbDampedEnergy_nonpos {n : ℕ} {x : ℝ} (hq : 0 < hermiteModePotential n x) :
    deriv (fun y => hermiteWkbEnergy n y * Real.exp (-(hermiteWkbGrowth n y))) x ≤ 0 := by
  let E := hermiteWkbEnergy n x
  let U := hermiteWkbPosition n x
  let W := hermiteWkbMomentum n x
  let B := hermiteWkbVariation n x
  let L := hermiteWkbGrowthDeriv n x
  let e := Real.exp (-(hermiteWkbGrowth n x))
  have h := (hasDerivAt_hermiteWkbEnergy hq).mul (hasDerivAt_hermiteWkbGrowth hq).neg.exp
  have hB : 0 ≤ B := by unfold B hermiteWkbVariation; positivity
  have hE : 0 ≤ E := by unfold E hermiteWkbEnergy; positivity
  have hUV : -(2 * U * W) ≤ E := by
    change -(2 * U * W) ≤ U ^ 2 + W ^ 2
    nlinarith only [sq_nonneg (U + W)]
  have hBE : B * (-(2 * U * W)) ≤ L * E :=
    (mul_le_mul_of_nonneg_left hUV hB).trans
      (mul_le_mul_of_nonneg_right (hermiteWkbVariation_le_growthDeriv hq) hE)
  change deriv ((hermiteWkbEnergy n) * (fun y => Real.exp ((-hermiteWkbGrowth n) y))) x ≤ 0
  rw [h.deriv]
  simp only [Pi.neg_apply]
  change -(2 * B * U * W) * e + E * (e * (-L)) ≤ 0
  nlinarith only [mul_le_mul_of_nonneg_right hBE (Real.exp_nonneg (-(hermiteWkbGrowth n x)))]

private theorem hermiteWkbEnergy_le_center_mul_exp {n : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hq : 0 < hermiteModePotential n x) :
    hermiteWkbEnergy n x ≤ hermiteWkbEnergy n 0 * Real.exp (hermiteWkbGrowth n x) := by
  let f (y : ℝ) := hermiteWkbEnergy n y * Real.exp (-(hermiteWkbGrowth n y))
  have hPos (y : ℝ) (hy : y ∈ Icc 0 x) : 0 < hermiteModePotential n y := by
    have hsq := pow_le_pow_left₀ hy.1 hy.2 2
    exact hq.trans_le (sub_le_sub_left hsq _)
  have hF (y : ℝ) (hy : y ∈ Icc 0 x) : DifferentiableAt ℝ f y :=
    ((hasDerivAt_hermiteWkbEnergy (hPos y hy)).mul
      (hasDerivAt_hermiteWkbGrowth (hPos y hy)).neg.exp).differentiableAt
  have hAnti : AntitoneOn f (Icc 0 x) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun y hy => (hF y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hF y (interior_subset hy)).differentiableWithinAt)
    (fun y hy => deriv_hermiteWkbDampedEnergy_nonpos (hPos y (interior_subset hy)))
  have hComp := hAnti (show 0 ∈ Icc 0 x from ⟨le_rfl, hx⟩) (show x ∈ Icc 0 x from ⟨hx, le_rfl⟩) hx
  have hZero : hermiteWkbGrowth n 0 = 0 := by simp [hermiteWkbGrowth]
  dsimp only [f] at hComp
  rw [hZero, neg_zero, Real.exp_zero, mul_one] at hComp
  calc
    _ = (hermiteWkbEnergy n x * Real.exp (-(hermiteWkbGrowth n x))) * Real.exp (hermiteWkbGrowth n x) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hComp (Real.exp_nonneg _)

private theorem hermiteWkbEnergy_center_bound (n : ℕ) :
    hermiteWkbEnergy n 0 ≤ 20 * hermiteFunction 0 0 ^ 2 := by
  let C := hermiteFunction 0 0 ^ 2
  let s := Real.sqrt ((n : ℝ) + 1)
  let r := Real.sqrt (hermiteModePotential n 0)
  have hS : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < r := Real.sqrt_pos.mpr (by
    unfold hermiteModePotential
    nlinarith only [Nat.cast_nonneg (α := ℝ) n])
  have hRs : hermiteWkbScale n 0 ^ 2 = r := Real.sq_sqrt hr.le
  have hLow : s ≤ r := Real.sqrt_le_sqrt (by
    unfold hermiteModePotential
    nlinarith only [Nat.cast_nonneg (α := ℝ) n])
  have hHigh : r ≤ 2 * s := by
    have h := Real.sqrt_le_sqrt (show hermiteModePotential n 0 ≤ 4 * ((n : ℝ) + 1) by
      unfold hermiteModePotential
      nlinarith only [Nat.cast_nonneg (α := ℝ) n])
    refine h.trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hZero : (0 : ℝ) ^ 2 ≤ ((n : ℝ) + 1) / 2 := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨h₁, h₂⟩ := hermiteFunction_sq_bounds_of_sq_le n hZero
  unfold hermiteWkbEnergy hermiteWkbPosition hermiteWkbMomentum hermiteWkbCorrection
  simp only [zero_div, neg_zero, zero_mul, add_zero, mul_pow, div_pow, hRs]
  have hC : 0 ≤ C := sq_nonneg _
  have hΦ : r * hermiteFunction n 0 ^ 2 ≤ 16 * C := by
    calc
      _ ≤ (2 * s) * (8 * C / s) := mul_le_mul hHigh h₁ (sq_nonneg _) (by positivity)
      _ = _ := by
        field_simp [hS.ne']
        ring
  have hD : deriv (hermiteFunction n) 0 ^ 2 / r ≤ 4 * C := by
    calc
      _ ≤ (4 * C * s) / r := div_le_div_of_nonneg_right h₂ hr.le
      _ ≤ (4 * C * s) / s := div_le_div_of_nonneg_left (by positivity) hS hLow
      _ = _ := by field_simp [hS.ne']
  exact (add_le_add hΦ hD).trans_eq (by unfold C; ring)

/-- The Hermite mode and its derivative have the turning-scale envelopes
where `x² ≤ (2n+1-x²)³`. -/
theorem exists_hermiteFunction_turning_sq_bounds : ∃ C ≥ 0, ∀ n : ℕ, ∀ x : ℝ,
    0 ≤ x → 0 < hermiteModePotential n x → x ^ 2 ≤ hermiteModePotential n x ^ 3 →
      hermiteFunction n x ^ 2 ≤ C / Real.sqrt (hermiteModePotential n x) ∧
        deriv (hermiteFunction n) x ^ 2 ≤ 3 * C * Real.sqrt (hermiteModePotential n x) := by
  let C₀ := 20 * hermiteFunction 0 0 ^ 2
  let C := C₀ * Real.exp (1 / 2)
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hC : 0 ≤ C := mul_nonneg hC₀ (Real.exp_nonneg _)
  refine ⟨C, hC, fun n x hx hq hTrans => ?_⟩
  let q := hermiteModePotential n x
  let r := Real.sqrt q
  let R := hermiteWkbScale n x
  let f := hermiteFunction n x
  let d := deriv (hermiteFunction n) x
  let t := hermiteWkbCorrection n x
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hR : 0 < R := Real.sqrt_pos.mpr hr
  have hqEq : r ^ 2 = q := Real.sq_sqrt hq.le
  have hRr : R ^ 2 = r := Real.sq_sqrt hr.le
  have hX : x ≤ r ^ 3 := by
    apply (sq_le_sq₀ hx (by positivity)).mp
    rw [← pow_mul, Nat.mul_comm 3 2, pow_mul, hqEq]
    exact hTrans
  have hg : hermiteWkbGrowth n x ≤ 1 / 2 := by
    change x / (2 * r ^ 3) ≤ 1 / 2
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hX])
  have hE : hermiteWkbEnergy n x ≤ C :=
    (hermiteWkbEnergy_le_center_mul_exp hx hq).trans
      (mul_le_mul (hermiteWkbEnergy_center_bound n) (Real.exp_le_exp.mpr hg) (Real.exp_nonneg _) hC₀)
  have hU : (R * f) ^ 2 ≤ C :=
    (le_add_of_nonneg_right (sq_nonneg (hermiteWkbMomentum n x))).trans hE
  have hP : ((d + t * f) / R) ^ 2 ≤ C :=
    (le_add_of_nonneg_left (sq_nonneg (hermiteWkbPosition n x))).trans hE
  have hPhi : f ^ 2 ≤ C / r := by
    rw [mul_pow, hRr, mul_comm] at hU
    exact (le_div_iff₀ hr).mpr hU
  have hV : (d + t * f) ^ 2 ≤ C * r := by
    rw [div_pow, hRr] at hP
    exact (div_le_iff₀ hr).mp hP
  have hCorrSq : t ^ 2 ≤ q / 4 := by
    change (-(x / (2 * q))) ^ 2 ≤ _
    rw [neg_sq, div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    refine (div_le_div_of_nonneg_right hTrans (by positivity)).trans_eq ?_
    change q ^ 3 / (4 * q ^ 2) = q / 4
    field_simp [show q ≠ 0 from hq.ne']
  have hCorr : (t * f) ^ 2 ≤ C * r / 4 := by
    rw [mul_pow]
    refine (mul_le_mul hCorrSq hPhi (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [← hqEq]
    field_simp [hr.ne']
  refine ⟨hPhi, ?_⟩
  have hD : d ^ 2 ≤ 2 * ((d + t * f) ^ 2 + (t * f) ^ 2) := by
    nlinarith only [sq_nonneg ((d + t * f) + (t * f))]
  exact hD.trans (by linarith only [hV, hCorr, mul_nonneg hC hr.le])

end LevyProbe
