module

public import Gaussian.TruncatedCauchyDerivativeTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform rapid spatial decay at the polynomial scales of LSY v4. -/

@[expose] public section

noncomputable section

open scoped NNReal Nat

namespace LevyProbe

/-- Exponential decay beyond a positive power of the size parameter absorbs
any prescribed real power, with a constant uniform for sizes at least one. -/
theorem exists_rpow_mul_exp_neg_rpow_div_le {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (r D : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℝ, 1 ≤ N →
      N^r * Real.exp (-(N^ε)/c) ≤ A * N^(-D) := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((r+D)/ε)
  have hOrder : r - ε*(m : ℝ) ≤ -D := by
    have h := (div_le_iff₀ hε).mp hm
    linarith only [h]
  let A : ℝ := (m.factorial : ℝ)*c^m
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro N hN
  have hN' : 0 < N := lt_of_lt_of_le zero_lt_one hN
  let q := N^ε/c
  have hq : 0 < q := by dsimp [q]; positivity
  have hf : 0 < (m.factorial : ℝ) := by positivity
  have hExp := Real.pow_div_factorial_le_exp q hq.le m
  have hInv := (inv_le_inv₀ (Real.exp_pos q) (div_pos (pow_pos hq m) hf)).mpr hExp
  have hPower : (N^ε)^m = N^(ε*(m : ℝ)) := (Real.rpow_mul_natCast hN'.le ε m).symm
  have hExpBound : Real.exp (-(N^ε)/c) ≤ A * N^(-(ε*(m : ℝ))) := by
    rw [neg_div, Real.exp_neg]
    change (Real.exp q)⁻¹ ≤ _
    refine hInv.trans_eq ?_
    rw [inv_div, show q^m = (N^ε)^m/c^m by dsimp only [q]; rw [div_pow],
      hPower, Real.rpow_neg hN'.le]
    dsimp only [A]
    rw [div_eq_mul_inv, inv_div, div_eq_mul_inv]
    ring
  calc
    _ ≤ N^r * (A*N^(-(ε*(m : ℝ)))) :=
      mul_le_mul_of_nonneg_left hExpBound (Real.rpow_nonneg hN'.le _)
    _ = A * N^(r-ε*(m : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hN']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hOrder) hA.le

private def truncatedCauchyDerivativeGlobalConstant (density : ℝ≥0) (k : ℕ) : ℝ :=
  3 * Real.exp (2 * (density : ℝ) * (Real.pi+1)) * (k.factorial : ℝ) *
    (Real.pi⁻¹ * ((Real.pi * (density : ℝ))⁻¹)^(k+1))

private def truncatedCauchyDerivativeTailCoefficient (density : ℝ≥0) : ℕ → ℝ
  | 0 => 8 * Real.exp (2 * (density : ℝ)) * (Real.pi⁻¹ * (Real.pi * (density : ℝ))⁻¹)
  | k+1 => 2 / (3 * 2^k) * truncatedCauchyDerivativeTailCoefficient density k +
    (3 * 2^k) * truncatedCauchyDerivativeGlobalConstant density (k+2)

private theorem truncatedCauchyDerivativeTailCoefficient_pos {density : ℝ≥0}
    (hDensity : 0 < density) (k : ℕ) : 0 < truncatedCauchyDerivativeTailCoefficient density k := by
  induction k with
  | zero =>
    change 0 < (density : ℝ) at hDensity
    dsimp [truncatedCauchyDerivativeTailCoefficient]
    positivity
  | succ k hk =>
    change 0 < (density : ℝ) at hDensity
    rw [truncatedCauchyDerivativeTailCoefficient]
    unfold truncatedCauchyDerivativeGlobalConstant
    positivity

private theorem truncatedCauchyDerivativeTailConstant_le_inv_pow {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hTimeCutoff : time ≤ cutoff)
    (hCutoffLe : cutoff ≤ 1) (k : ℕ) :
    let γ := Real.pi * (density : ℝ) * (time : ℝ)
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    let width := 3 * (cutoff : ℝ)
    let C := 8 * Real.exp u * (Real.pi⁻¹ * γ⁻¹)
    let M := fun j : ℕ => Real.toNNReal
      (3 * Real.exp (u * (Real.pi+1)) * ((j.factorial : ℝ) / γ^j) * (Real.pi⁻¹ * γ⁻¹))
    exponentialDerivativeTailConstant width C M k ≤
      truncatedCauchyDerivativeTailCoefficient density k * ((time : ℝ)⁻¹)^(k+2) := by
  let a := Real.pi * (density : ℝ)
  let γ := a * (time : ℝ)
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let width := 3 * (cutoff : ℝ)
  let C := 8 * Real.exp u * (Real.pi⁻¹ * γ⁻¹)
  let M := fun j : ℕ => Real.toNNReal
    (3 * Real.exp (u * (Real.pi+1)) * ((j.factorial : ℝ)/γ^j) * (Real.pi⁻¹ * γ⁻¹))
  have ht : 0 < (time : ℝ) := hTime
  have hρ : 0 < (density : ℝ) := hDensity
  have htη : (time : ℝ) ≤ (cutoff : ℝ) := hTimeCutoff
  have hη : 0 < (cutoff : ℝ) := ht.trans_le htη
  have hη1 : (cutoff : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hCutoffLe
  have ha : 0 < a := mul_pos Real.pi_pos hρ
  have hγ : 0 < γ := mul_pos ha ht
  have hRate : u ≤ 2 * (density : ℝ) := by
    calc
      _ = (2*(density : ℝ))*((time : ℝ)/(cutoff : ℝ)) := by dsimp only [u]; ring
      _ ≤ (2*(density : ℝ))*1 := mul_le_mul_of_nonneg_left ((div_le_one hη).mpr htη) (by positivity)
      _ = _ := mul_one _
  have hC : C ≤ truncatedCauchyDerivativeTailCoefficient density 0 * (time : ℝ)⁻¹ := calc
    _ ≤ 8 * Real.exp (2*(density : ℝ)) * (Real.pi⁻¹*γ⁻¹) := by
      dsimp only [C]
      gcongr
    _ = _ := by
      change _ = 8 * Real.exp (2 * (density : ℝ)) * (Real.pi⁻¹ * a⁻¹) * (time : ℝ)⁻¹
      rw [show γ⁻¹ = a⁻¹ * (time : ℝ)⁻¹ by dsimp only [γ]; rw [mul_inv]]
      ring
  have hM (j : ℕ) : (M j : ℝ) ≤ truncatedCauchyDerivativeGlobalConstant density j *
      ((time : ℝ)⁻¹)^(j+1) := by
    dsimp only [M]
    rw [Real.coe_toNNReal _ (by positivity)]
    calc
      _ ≤ 3 * Real.exp (2*(density : ℝ)*(Real.pi+1)) * ((j.factorial : ℝ)/γ^j) *
        (Real.pi⁻¹*γ⁻¹) := by
          gcongr
      _ = _ := by
        change _ = 3 * Real.exp (2 * (density : ℝ) * (Real.pi+1)) * (j.factorial : ℝ) *
          (Real.pi⁻¹ * (a⁻¹)^(j+1)) * ((time : ℝ)⁻¹)^(j+1)
        dsimp only [γ]
        simp only [div_eq_mul_inv, mul_pow, mul_inv, ← inv_pow, pow_succ]
        ring
  have hTimeInv : 1 ≤ (time : ℝ)⁻¹ := by
    simpa only [inv_one] using (inv_le_inv₀ zero_lt_one ht).mpr (htη.trans hη1)
  have hCutoffInv : (cutoff : ℝ)⁻¹ ≤ (time : ℝ)⁻¹ := (inv_le_inv₀ hη ht).mpr htη
  change exponentialDerivativeTailConstant width C M k ≤ _
  induction k with
  | zero =>
    refine hC.trans (mul_le_mul_of_nonneg_left ?_ (truncatedCauchyDerivativeTailCoefficient_pos hDensity 0).le)
    simpa only [pow_one] using (pow_le_pow_right₀ hTimeInv (by decide : 1 ≤ 0+2))
  | succ k hk =>
    let w : ℝ := 3 * 2^k
    have hw : 0 < w := by dsimp [w]; positivity
    have hWidth : (2 : ℝ)^k * width = w * (cutoff : ℝ) := by dsimp only [w, width]; ring
    have hInv : ((2 : ℝ)^k * width)⁻¹ ≤ w⁻¹ * (time : ℝ)⁻¹ := by
      rw [hWidth, mul_inv]
      exact mul_le_mul_of_nonneg_left hCutoffInv (inv_nonneg.mpr hw.le)
    have hWidths : (2 : ℝ)^k * width ≤ w := by
      rw [hWidth]
      exact mul_le_of_le_one_right hw.le hη1
    rw [exponentialDerivativeTailConstant, truncatedCauchyDerivativeTailCoefficient]
    calc
      _ ≤ 2 * (truncatedCauchyDerivativeTailCoefficient density k * ((time : ℝ)⁻¹)^(k+2)) *
          (w⁻¹ * (time : ℝ)⁻¹) + w * (truncatedCauchyDerivativeGlobalConstant density (k+2) *
            ((time : ℝ)⁻¹)^(k+2+1)) := by
        rw [div_eq_mul_inv]
        exact add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hInv (by positivity)
            (by positivity [truncatedCauchyDerivativeTailCoefficient_pos hDensity k]))
          (mul_le_mul hWidths (hM (k+2)) (NNReal.coe_nonneg _) hw.le)
      _ = _ := by
        change _ = (2/w * truncatedCauchyDerivativeTailCoefficient density k +
          w * truncatedCauchyDerivativeGlobalConstant density (k+2)) * ((time : ℝ)⁻¹)^(k+2+1)
        rw [pow_succ ((time : ℝ)⁻¹) (k+2)]
        ring

/-- `universalityperturbation2`: the cutoff heat kernel and all of its fixed
spatial derivatives are bounded by any prescribed inverse power of the size
when the distance exceeds the cutoff by a positive power of the size. The
constant is uniform over the polynomial time window of LSY v4 (5.32). -/
theorem exists_abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le_power_tail
    {density : ℝ≥0} (hDensity : 0 < density) {ε : ℝ} (hε : 0 < ε) (D₁ D₂ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (time cutoff : ℝ≥0) (x : ℝ), 1 ≤ N →
      N^(-D₁) ≤ (time : ℝ) → time ≤ cutoff → cutoff ≤ 1 →
      N^ε * (cutoff : ℝ) ≤ |x| →
      |iteratedDeriv k (truncatedCauchyLebesgueDensity time density cutoff) x| ≤ C * N^(-D₂) := by
  let r := D₁*((k+2 : ℕ) : ℝ)
  let c : ℝ := 3*2^k
  let B := truncatedCauchyDerivativeTailCoefficient density k
  have hc : 0 < c := by dsimp only [c]; positivity
  have hB : 0 < B := truncatedCauchyDerivativeTailCoefficient_pos hDensity k
  obtain ⟨A, hA, hRapid⟩ := exists_rpow_mul_exp_neg_rpow_div_le hε hc r D₂
  refine ⟨B*A, mul_pos hB hA, ?_⟩
  intro N time cutoff x hN hLower hTimeCutoff hCutoffLe hFar
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hZeroRpow : 0 < N^(-D₁) := Real.rpow_pos_of_pos hN' _
  have ht : 0 < (time : ℝ) := hZeroRpow.trans_le hLower
  have hTime : 0 < time := ht
  have hCutoff : 0 < cutoff := hTime.trans_le hTimeCutoff
  have hη : 0 < (cutoff : ℝ) := hCutoff
  have hTimeInv : ((time : ℝ)⁻¹)^(k+2) ≤ N^r := by
    rw [inv_pow]
    calc
      _ ≤ ((N^(-D₁))^(k+2))⁻¹ :=
        (inv_le_inv₀ (pow_pos ht _) (pow_pos hZeroRpow _)).mpr (pow_le_pow_left₀ hZeroRpow.le hLower _)
      _ = _ := by
        rw [← Real.rpow_mul_natCast hN'.le, neg_mul, Real.rpow_neg hN'.le, inv_inv]
  have hExponential : Real.exp (-|x|/((2 : ℝ)^k*(3*(cutoff : ℝ)))) ≤
      Real.exp (-(N^ε)/c) := by
    apply Real.exp_le_exp.mpr
    rw [show (2 : ℝ)^k*(3*(cutoff : ℝ)) = c*(cutoff : ℝ) by dsimp only [c]; ring]
    apply (div_le_iff₀ (mul_pos hc hη)).mpr
    have hCancel : (-(N^ε)/c)*(c*(cutoff : ℝ)) = -(N^ε*(cutoff : ℝ)) := by
      field_simp [hc.ne']
    rw [hCancel]
    exact neg_le_neg hFar
  have hDeriv := abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le_exp_tail hTime hDensity hCutoff k x
  have hCoefficient := truncatedCauchyDerivativeTailConstant_le_inv_pow
    hTime hDensity hTimeCutoff hCutoffLe k
  dsimp only at hDeriv hCoefficient
  calc
    _ ≤ _ := hDeriv
    _ ≤ (B*((time : ℝ)⁻¹)^(k+2)) * Real.exp (-(N^ε)/c) :=
      mul_le_mul hCoefficient hExponential (by positivity) (by positivity)
    _ ≤ (B*N^r) * Real.exp (-(N^ε)/c) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTimeInv hB.le) (by positivity)
    _ = B*(N^r * Real.exp (-(N^ε)/c)) := by ring
    _ ≤ B*(A*N^(-D₂)) := mul_le_mul_of_nonneg_left (hRapid N hN) hB.le
    _ = _ := by ring

end LevyProbe
