module

public import Gaussian.GOEShiftFullHeightError
public import Gaussian.GOEShiftLoopCoefficientRates

/-! A polynomial bound for the complete finite GOE characteristic error. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- A constant for the explicit split at heights `n^(32q-1)` and `n^(-q)`. -/
def goeShiftHeightRateConstant (q M : ℝ) : ℝ :=
  let U := 2*Real.pi^2+8+4*Real.pi+4+2*M
  let V := 6*M
  let A := 2*Real.pi+4+2*Real.pi⁻¹*M*Real.sqrt Real.pi
  2*M*A + 2*(M*(2*U+V*(1+q⁻¹)) + M^2*(4*U+2*V))

theorem goeShiftHeightRateConstant_nonneg {q M : ℝ} (hq : 0 ≤ q) (hM : 0 ≤ M) :
    0 ≤ goeShiftHeightRateConstant q M := by
  unfold goeShiftHeightRateConstant
  dsimp only
  positivity

/-- With the mesoscopic parameter (64q), each part of the error is
bounded by a negative power, uniformly through frequency `n^q`. -/
theorem goeShiftFullHeightErrorEnvelope_le_power
    {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 < q) (hq' : q < 1/128)
    {f : ℝ → ℝ} {p C₁ s M Lχ : ℝ} (hM : 0 ≤ M) (hp₀ : 0 ≤ p)
    (hp : p ≤ (n : ℝ)^(-10 : ℝ)) (hC₁₀ : 0 ≤ C₁)
    (hC₁ : C₁ ≤ M*(n : ℝ)^(1-64*q)) (hs : |s| ≤ (n : ℝ)^q)
    (hL₀ : (∫ x, |f x|) ≤ M) (hL₁ : (∫ x, |deriv f x|) ≤ M)
    (hL₂ : (∫ x, |deriv (deriv f) x|) ≤ M*(n : ℝ)^(1-64*q))
    (hχ₀ : 0 ≤ Lχ) (hχ : Lχ ≤ M) :
    goeShiftFullHeightErrorEnvelope n ((n : ℝ)^(q-1)) p f C₁ s
      ((n : ℝ)^(32*q-1)) ((n : ℝ)^(-q)) 1 Lχ ≤
      goeShiftHeightRateConstant q M * (n : ℝ)^(-4*q) := by
  let N := (n : ℝ)
  let r := N^(32*q-1)
  let H := N^(-q)
  let δ := N^(q-1)
  let L₀ := ∫ x, |f x|
  let L₁ := ∫ x, |deriv f x|
  let L₂ := ∫ x, |deriv (deriv f) x|
  let U := goeShiftLoopQuadraticErrorCoefficient n δ p f s
  let V := goeShiftLoopLinearErrorCoefficient δ p f C₁ s
  let D := 2*Real.pi^2+8+4*Real.pi+4+2*M
  let E := 6*M
  let C := 2*Real.pi+4+2*Real.pi⁻¹*M*Real.sqrt Real.pi
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt hn)
  have hPow (a b : ℝ) (h : a ≤ b) : N^a ≤ N^b := Real.rpow_le_rpow_of_exponent_le hN₁ h
  have hPos (a : ℝ) : 0 < N^a := Real.rpow_pos_of_pos hN _
  have hNon (a : ℝ) : 0 ≤ N^a := (hPos a).le
  have hr : 0 < r := hPos _
  have hH : 0 < H := hPos _
  have hδ : 0 ≤ δ := hNon _
  have hL₀₀ : 0 ≤ L₀ := integral_nonneg fun _ => abs_nonneg _
  have hL₁₀ : 0 ≤ L₁ := integral_nonneg fun _ => abs_nonneg _
  have hL₂₀ : 0 ≤ L₂ := integral_nonneg fun _ => abs_nonneg _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hU₀ : 0 ≤ U := by dsimp only [U, goeShiftLoopQuadraticErrorCoefficient]; positivity
  have hV₀ : 0 ≤ V := by dsimp only [V, goeShiftLoopLinearErrorCoefficient]; positivity
  obtain ⟨hU : U ≤ D*N^(2*q-1), hV : V ≤ E*N^(-62*q)⟩ :=
    goeShiftLoopErrorCoefficients_le_powers hn hq hM hp₀ hp hC₁₀ hC₁ hs hL₁ hL₂
  have hrInv : r⁻¹ = N^(1-32*q) := by
    dsimp only [r]
    rw [← Real.rpow_neg hN.le, show -(32*q-1)=1-32*q by ring]
  have hHInv : H⁻¹ = N^q := by dsimp only [H]; rw [Real.rpow_neg hN.le, inv_inv]
  have hHalf : (H/2)⁻¹ = 2*N^q := by rw [inv_div, div_eq_mul_inv, hHInv]
  have hHalfSq : (H/2)⁻¹^2 = 4*N^(2*q) := by
    rw [hHalf, mul_pow, pow_two (N^q), ← Real.rpow_add hN, show q+q=2*q by ring]
    norm_num
  have hH₁ : H ≤ 1 := by simpa only [Real.rpow_zero] using hPow (-q) 0 (by linarith only [hq])
  have hSqrtInv : (Real.sqrt H)⁻¹ ≤ N^q := by
    rw [← hHInv]
    apply inv_anti₀ hH
    have hSq : H*H ≤ H := mul_le_of_le_one_right hH.le hH₁
    nlinarith only [hSq, Real.sq_sqrt hH.le, Real.sqrt_nonneg H, hH.le]
  have hNδ : N*δ = N^q := by
    change N*N^(q-1) = _
    rw [show N*N^(q-1) = N^(1:ℝ)*N^(q-1) by rw [Real.rpow_one],
      ← Real.rpow_add hN, show (1:ℝ)+(q-1)=q by ring]
  have hNP : N*p ≤ N^q := by
    calc
      _ ≤ N*N^(-10:ℝ) := mul_le_mul_of_nonneg_left hp hN.le
      _ = N^(-9:ℝ) := by
        rw [show N*N^(-10:ℝ) = N^(1:ℝ)*N^(-10:ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hN]
        congr 1
        norm_num
      _ ≤ _ := hPow _ _ (by linarith only [hq])
  have hR₂ : r*L₂ ≤ M*N^(-32*q) := by
    have hb := mul_le_mul_rpow_bounds hN (A := 1)
      (show r ≤ 1*N^(32*q-1) by simpa only [one_mul] using (le_rfl : r ≤ r))
      hL₂ hL₂₀ zero_le_one
    simpa only [one_mul, show (32*q-1)+(1-64*q)=-32*q by ring] using hb
  have hRoot : Real.sqrt (C₁*L₁)*Real.sqrt (Real.pi*r) ≤ M*Real.sqrt Real.pi := by
    have hCL : C₁*L₁ ≤ M^2*N^(1-64*q) :=
      (mul_le_mul hC₁ hL₁ hL₁₀ (mul_nonneg hM (hNon _))).trans_eq (by ring)
    have hR := mul_le_mul_rpow_bounds hN (B := 1) hCL
      (show r ≤ 1*N^(32*q-1) by simpa only [one_mul] using (le_rfl : r ≤ r))
      hr.le (sq_nonneg M)
    have hR' : C₁*L₁*r ≤ M^2 := by
      refine (by simpa only [mul_one, show (1-64*q)+(32*q-1)=-32*q by ring] using hR :
        C₁*L₁*r ≤ M^2*N^(-32*q)).trans ?_
      simpa only [Real.rpow_zero, mul_one] using
        mul_le_mul_of_nonneg_left (hPow (-32*q) 0 (by linarith only [hq])) (sq_nonneg M)
    rw [← Real.sqrt_mul (mul_nonneg hC₁₀ hL₁₀),
      show C₁*L₁*(Real.pi*r)=Real.pi*(C₁*L₁*r) by ring]
    calc
      _ ≤ Real.sqrt (Real.pi*M^2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR' Real.pi_pos.le)
      _ = _ := by rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hM, mul_comm]
  let A := 2*N*(δ*Real.pi+2*p)+2*|s| *(Real.pi⁻¹*Real.sqrt (C₁*L₁)*Real.sqrt (Real.pi*r))
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hA : A ≤ C*N^q := by
    have hFirst : 2*N*(δ*Real.pi+2*p) ≤ (2*Real.pi+4)*N^q := by
      rw [show 2*N*(δ*Real.pi+2*p) = 2*Real.pi*(N*δ)+4*(N*p) by ring, hNδ]
      linarith only [mul_le_mul_of_nonneg_left hNP (by norm_num : 0 ≤ (4:ℝ))]
    have hP : Real.pi⁻¹*Real.sqrt (C₁*L₁)*Real.sqrt (Real.pi*r) ≤
        Real.pi⁻¹*(M*Real.sqrt Real.pi) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hRoot (by positivity)
    calc
      _ ≤ (2*Real.pi+4)*N^q + 2*(N^q*(Real.pi⁻¹*(M*Real.sqrt Real.pi))) := by
        dsimp only [A]
        rw [mul_assoc 2 |s|]
        exact add_le_add hFirst (mul_le_mul_of_nonneg_left
          (mul_le_mul hs hP (by positivity) (hNon _)) zero_le_two)
      _ = _ := by dsimp only [C]; ring
  have hSmall : 2*r*L₂*A ≤ (2*M*C)*N^(-4*q) := by
    have h := mul_le_mul_rpow_bounds hN hR₂ hA hA₀ hM
    have h' : r*L₂*A ≤ M*C*N^(-4*q) := by
      refine h.trans (mul_le_mul_of_nonneg_left (hPow _ _ (by linarith only [hq])) (mul_nonneg hM hC))
    calc
      _ = 2*(r*L₂*A) := by ring
      _ ≤ 2*(M*C*N^(-4*q)) := mul_le_mul_of_nonneg_left h' zero_le_two
      _ = _ := by ring
  have hLog₀ : 0 ≤ 1+Real.log (H/r) := by
    have hRH : r ≤ H := hPow _ _ (by linarith only [hq'])
    have hLog := Real.log_nonneg ((le_div_iff₀ hr).2 (by simpa only [one_mul] using hRH))
    linarith only [hLog]
  have hLog : 1+Real.log (H/r) ≤ (1+q⁻¹)*N^q := by
    have hL : Real.log (H/r) = (1-33*q)*Real.log N := by
      rw [Real.log_div hH.ne' hr.ne']
      dsimp only [H,r]
      rw [Real.log_rpow hN, Real.log_rpow hN]
      ring
    have hLn₀ := Real.log_nonneg hN₁
    have hLn := Real.log_le_rpow_div hN.le hq
    have hOne : 1 ≤ N^q := by simpa only [Real.rpow_zero] using hPow 0 q hq.le
    rw [div_eq_mul_inv] at hLn
    rw [hL]
    have hT := mul_nonpos_of_nonpos_of_nonneg (show -33*q ≤ 0 by linarith only [hq]) hLn₀
    linarith only [hLn, hOne, hT]
  have hUr : U*r⁻¹ ≤ D*N^(-4*q) := by
    have h := mul_le_mul_rpow_bounds hN (B := 1) hU
      (show r⁻¹ ≤ 1*N^(1-32*q) by rw [hrInv, one_mul]) (inv_nonneg.mpr hr.le) hD
    refine (by simpa only [mul_one] using h : U*r⁻¹ ≤ D*N^((2*q-1)+(1-32*q))).trans ?_
    exact mul_le_mul_of_nonneg_left (hPow _ _ (by linarith only [hq])) hD
  have hVlog : V*(1+Real.log (H/r)) ≤ E*(1+q⁻¹)*N^(-4*q) := by
    exact (mul_le_mul_rpow_bounds hN hV hLog hLog₀ hE).trans
      (mul_le_mul_of_nonneg_left (hPow _ _ (by linarith only [hq])) (by positivity))
  have hCore : L₁*(2*U*r⁻¹+V*(1+Real.log (H/r))) ≤
      M*(2*D+E*(1+q⁻¹))*N^(-4*q) := by
    have hSum : 2*U*r⁻¹+V*(1+Real.log (H/r)) ≤ (2*D+E*(1+q⁻¹))*N^(-4*q) := by
      rw [mul_assoc]
      have h := add_le_add (mul_le_mul_of_nonneg_left hUr zero_le_two) hVlog
      convert h using 1 <;> ring
    exact (mul_le_mul hL₁ hSum (by positivity) hM).trans_eq (by ring)
  have hUH : U*(H/2)⁻¹^2 ≤ (4*D)*N^((2*q-1)+2*q) := by
    have h := mul_le_mul_rpow_bounds hN (B := 4) hU
      (show (H/2)⁻¹^2 ≤ 4*N^(2*q) by rw [hHalfSq]) (sq_nonneg _) hD
    simpa only [mul_comm D 4] using h
  have hVH : V*(H/2)⁻¹ ≤ (2*E)*N^((-62*q)+q) := by
    have h := mul_le_mul_rpow_bounds hN (B := 2) hV
      (show (H/2)⁻¹ ≤ 2*N^q by rw [hHalf]) (by positivity) hE
    simpa only [mul_comm E 2] using h
  have hOuter1 : (Real.sqrt H)⁻¹*(U*(H/2)⁻¹^2) ≤ (4*D)*N^(-4*q) := by
    have h := mul_le_mul_rpow_bounds hN (A := 1)
      (by simpa only [one_mul] using hSqrtInv) hUH (by positivity) zero_le_one
    refine (by simpa only [one_mul] using h :
      (Real.sqrt H)⁻¹*(U*(H/2)⁻¹^2) ≤ (4*D)*N^(q+((2*q-1)+2*q))).trans ?_
    exact mul_le_mul_of_nonneg_left (hPow _ _ (by linarith only [hq'])) (by positivity)
  have hOuter2 : (Real.sqrt H)⁻¹*(V*(H/2)⁻¹) ≤ (2*E)*N^(-4*q) := by
    have h := mul_le_mul_rpow_bounds hN (A := 1)
      (by simpa only [one_mul] using hSqrtInv) hVH (by positivity) zero_le_one
    refine (by simpa only [one_mul] using h :
      (Real.sqrt H)⁻¹*(V*(H/2)⁻¹) ≤ (2*E)*N^(q+((-62*q)+q))).trans ?_
    exact mul_le_mul_of_nonneg_left (hPow _ _ (by linarith only [hq])) (by positivity)
  have hOuter : L₀*Lχ*(Real.sqrt H)⁻¹*(U*(H/2)⁻¹^2+V*(H/2)⁻¹) ≤
      M^2*(4*D+2*E)*N^(-4*q) := by
    have hZ : (Real.sqrt H)⁻¹*(U*(H/2)⁻¹^2+V*(H/2)⁻¹) ≤ (4*D+2*E)*N^(-4*q) := by
      rw [mul_add]
      convert add_le_add hOuter1 hOuter2 using 1 <;> ring
    rw [mul_assoc L₀ Lχ]
    calc
      _ = (L₀*Lχ)*((Real.sqrt H)⁻¹*(U*(H/2)⁻¹^2+V*(H/2)⁻¹)) := by ring
      _ ≤ (M*M)*((4*D+2*E)*N^(-4*q)) :=
        mul_le_mul (mul_le_mul hL₀ hχ hχ₀ hM) hZ (by positivity) (mul_nonneg hM hM)
      _ = _ := by ring
  change 2*r*L₂*(2*N*(δ*Real.pi+2*p)+2*|s| *1⁻¹*
    (Real.pi⁻¹*Real.sqrt (C₁*L₁)*Real.sqrt (Real.pi*r))) +
    2*(L₁*(2*(1⁻¹*U)*r⁻¹+(1⁻¹*V)*(1+Real.log (H/r)))+
      L₀*Lχ*(Real.sqrt H)⁻¹*(U*(H/2)⁻¹^2+V*(H/2)⁻¹)) ≤ _
  simp only [inv_one, mul_one, one_mul]
  change 2*r*L₂*A + 2*(L₁*(2*U*r⁻¹+V*(1+Real.log (H/r))) +
    L₀*Lχ*(Real.sqrt H)⁻¹*(U*(H/2)⁻¹^2+V*(H/2)⁻¹)) ≤ _
  refine (add_le_add hSmall (mul_le_mul_of_nonneg_left (add_le_add hCore hOuter) zero_le_two)).trans_eq ?_
  change _ = (2*M*C+2*(M*(2*D+E*(1+q⁻¹))+M^2*(4*D+2*E)))*N^(-4*q)
  ring

end LevyProbe
