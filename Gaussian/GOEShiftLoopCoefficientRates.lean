module

public import Gaussian.GOEShiftCovarianceCDFError
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Polynomial sizes of the two GOE loop error coefficients. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- Multiply two nonnegative monomial bounds without losing a power. -/
theorem mul_le_mul_rpow_bounds {N x y A B a b : ℝ} (hN : 0 < N)
    (hx : x ≤ A*N^a) (hy : y ≤ B*N^b) (hy₀ : 0 ≤ y) (hA : 0 ≤ A) :
    x*y ≤ (A*B)*N^(a+b) := by
  refine (mul_le_mul hx hy hy₀ (mul_nonneg hA (Real.rpow_nonneg hN.le _))).trans_eq ?_
  rw [Real.rpow_add hN]
  ring

/-- The CDF input and mesoscopic derivative bounds give the two explicit
polynomial coefficients in the GOE resolvent covariance. -/
theorem goeShiftLoopErrorCoefficients_le_powers
    {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 < q)
    {f : ℝ → ℝ} {p C₁ s M : ℝ} (hM : 0 ≤ M) (hp₀ : 0 ≤ p)
    (hp : p ≤ (n : ℝ)^(-10 : ℝ)) (hC₁₀ : 0 ≤ C₁)
    (hC₁ : C₁ ≤ M*(n : ℝ)^(1-64*q))
    (hs : |s| ≤ (n : ℝ)^q)
    (hL₁ : (∫ x, |deriv f x|) ≤ M)
    (hL₂ : (∫ x, |deriv (deriv f) x|) ≤ M*(n : ℝ)^(1-64*q)) :
    let δ := (n : ℝ)^(q-1)
    goeShiftLoopQuadraticErrorCoefficient n δ p f s ≤
      (2*Real.pi^2+8+4*Real.pi+4+2*M)*(n : ℝ)^(2*q-1) ∧
    goeShiftLoopLinearErrorCoefficient δ p f C₁ s ≤ 6*M*(n : ℝ)^(-62*q) := by
  intro δ
  let N := (n : ℝ)
  let L₁ := ∫ x, |deriv f x|
  let L₂ := ∫ x, |deriv (deriv f) x|
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt hn)
  have hPow (a b : ℝ) (h : a ≤ b) : N^a ≤ N^b :=
    Real.rpow_le_rpow_of_exponent_le hN₁ h
  have hNon (a : ℝ) : 0 ≤ N^a := Real.rpow_nonneg hN.le _
  have hL₁₀ : 0 ≤ L₁ := integral_nonneg fun _ => abs_nonneg _
  have hL₂₀ : 0 ≤ L₂ := integral_nonneg fun _ => abs_nonneg _
  have hProduct (a b A B : ℝ) : (A*N^a)*(B*N^b) = (A*B)*N^(a+b) := by
    rw [Real.rpow_add hN]
    ring
  have hNδ : N*(δ*Real.pi)^2 = Real.pi^2*N^(2*q-1) := by
    change N*(N^(q-1)*Real.pi)^2 = _
    calc
      _ = (Real.pi*N^(q-1))*(Real.pi*N^(q-1))*(1*N^(1:ℝ)) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by
        rw [hProduct, hProduct, mul_one, ← pow_two, show (q-1)+(q-1)+(1:ℝ) = 2*q-1 by ring]
  have hNP : N*p ≤ N^(2*q-1) := by
    calc
      _ ≤ N*N^(-10:ℝ) := mul_le_mul_of_nonneg_left hp hN.le
      _ = N^(-9:ℝ) := by
        rw [show N*N^(-10:ℝ) = N^(1:ℝ)*N^(-10:ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hN]
        congr 1
        norm_num
      _ ≤ _ := hPow _ _ (by linarith only [hq])
  have hp' : p ≤ N^(2*q-1) := hp.trans (hPow _ _ (by linarith only [hq]))
  have hδ' : δ ≤ N^(2*q-1) := hPow _ _ (by linarith only [hq])
  have hsδ : |s| *δ ≤ N^(2*q-1) := by
    have h := mul_le_mul_rpow_bounds hN (A := 1) (B := 1)
      (by simpa only [one_mul] using hs)
      (by simp only [one_mul]; rfl : δ ≤ 1*N^(q-1)) (hNon (q-1)) zero_le_one
    simpa only [one_mul, show q+(q-1)=2*q-1 by ring] using h
  have hsδL : (|s| *δ)*L₁ ≤ M*N^(2*q-1) := by
    calc
      _ ≤ N^(2*q-1)*M := mul_le_mul hsδ hL₁ hL₁₀ (hNon (2*q-1))
      _ = _ := mul_comm _ _
  constructor
  · change N*(2*(δ*Real.pi)^2+8*p)+4*Real.pi*δ+4*p+2*|s| *δ*L₁ ≤ _
    have hVal : N*(2*(δ*Real.pi)^2+8*p)+4*Real.pi*δ+4*p+2*|s| *δ*L₁ =
        2*(N*(δ*Real.pi)^2)+8*(N*p)+4*Real.pi*δ+4*p+2*((|s| *δ)*L₁) := by ring
    rw [hVal, hNδ]
    calc
      _ ≤ 2*(Real.pi^2*N^(2*q-1))+8*N^(2*q-1)+4*Real.pi*N^(2*q-1)+
          4*N^(2*q-1)+2*(M*N^(2*q-1)) :=
        add_le_add (add_le_add (add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hNP (by norm_num)))
          (mul_le_mul_of_nonneg_left hδ' (by positivity)))
          (mul_le_mul_of_nonneg_left hp' (by norm_num)))
          (mul_le_mul_of_nonneg_left hsδL zero_le_two)
      _ = _ := by ring
  · have hδL₂ : δ*L₂ ≤ M*N^(-63*q) := by
      have h := mul_le_mul_rpow_bounds hN (A := 1)
        (show δ ≤ 1*N^(q-1) by simpa only [one_mul] using (le_rfl : δ ≤ δ))
        hL₂ hL₂₀ zero_le_one
      simpa only [one_mul, show (q-1)+(1-64*q)=-63*q by ring] using h
    have hCP : C₁*p ≤ M*N^(-63*q) := by
      have h := mul_le_mul_rpow_bounds hN (B := 1) hC₁ (by simpa only [one_mul] using hp) hp₀ hM
      refine (by simpa only [mul_one] using h : C₁*p ≤ M*N^((1-64*q)+(-10))).trans ?_
      exact mul_le_mul_of_nonneg_left (hPow _ _ (by linarith only [hq])) hM
    have hSum : δ*L₂+2*C₁*p ≤ (3*M)*N^(-63*q) := by
      have h := add_le_add hδL₂ (mul_le_mul_of_nonneg_left hCP zero_le_two)
      convert h using 1 <;> ring
    have h := mul_le_mul_rpow_bounds hN (A := 1) (B := 3*M)
      (by simpa only [one_mul] using hs) hSum (by positivity) zero_le_one
    change 2*|s| *(δ*L₂+2*C₁*p) ≤ _
    calc
      _ = 2*(|s| *(δ*L₂+2*C₁*p)) := by ring
      _ ≤ 2*((1*(3*M))*N^(q+(-63*q))) := mul_le_mul_of_nonneg_left h zero_le_two
      _ = _ := by rw [show q+(-63*q)=-62*q by ring]; ring

end LevyProbe
