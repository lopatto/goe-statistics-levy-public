module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! The three-strip variance bound at the mesoscopic scale of the shift test. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- Arithmetic of the three-strip estimate, retaining the width of the lower
strip and a separate far derivative norm. -/
theorem deformedShiftDeletionContour_bound_mesoscopic
    {n C h ℓ q R B J L₀ L₁ L₂ Lfar : ℝ}
    (hn : 0 < n) (hC : 0 ≤ C) (hh : 0 ≤ h) (hℓ : 0 ≤ ℓ) (hq : 0 < q)
    (hq₁ : q ≤ 1) (hJR : 0 ≤ J) (hB : 0 ≤ B)
    (hR₁ : 1 ≤ R) (hRN : Real.sqrt (n*q) ≤ R)
    (hℓN : ℓ*Real.sqrt (n*q) ≤ q)
    (h₀ : L₀ ≤ B*R) (h₁ : L₁ ≤ B) (h₂ : L₂ ≤ B/q) (hfar : Lfar ≤ B/R) :
    (8*ℓ*L₂+4*Real.sqrt (C/n)*Real.sqrt q*L₂+16*Real.sqrt (C/n)/Real.sqrt q*L₁+
      8*h*Lfar+2*J*Real.sqrt ((C/n)/R^3)*L₀)/(2*Real.pi) ≤
      (8+20*Real.sqrt C+8*h+2*J*Real.sqrt C)*B/(2*Real.pi*Real.sqrt (n*q)) := by
  let w := Real.sqrt (n*q)
  have hw : 0 < w := Real.sqrt_pos.2 (mul_pos hn hq)
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hqS := Real.sqrt_pos.2 hq
  have hQ : Real.sqrt q*Real.sqrt q = q := by
    rw [← sq,Real.sq_sqrt hq.le]
  have hV : Real.sqrt (C/n)/Real.sqrt q = Real.sqrt C/w := by
    rw [Real.sqrt_div hC]
    unfold w
    rw [Real.sqrt_mul hn.le,div_div]
  have hLL : ℓ*(B/q) ≤ B/w := by
    calc
      _ = (ℓ*w)/q*(B/w) := by field_simp
      _ ≤ 1*(B/w) := mul_le_mul_of_nonneg_right
        ((div_le_one hq).2 hℓN) (div_nonneg hB hw.le)
      _ = _ := one_mul _
  have hLow : 8*ℓ*L₂ ≤ 8*(B/w) := by
    calc
      _ ≤ (8*ℓ)*(B/q) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = 8*(ℓ*(B/q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLL (by norm_num)
  have hMid₂ : 4*Real.sqrt (C/n)*Real.sqrt q*L₂ ≤ 4*Real.sqrt C*(B/w) := by
    calc
      _ ≤ 4*Real.sqrt (C/n)*Real.sqrt q*(B/q) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = 4*Real.sqrt (C/n)*Real.sqrt q*(B/(Real.sqrt q*Real.sqrt q)) := by rw [hQ]
      _ = 4*(Real.sqrt (C/n)/Real.sqrt q)*B := by field_simp
      _ = _ := by rw [hV]; ring
  have hMid₁ : 16*Real.sqrt (C/n)/Real.sqrt q*L₁ ≤ 16*Real.sqrt C*(B/w) := by
    calc
      _ ≤ 16*Real.sqrt (C/n)/Real.sqrt q*B :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by rw [mul_div_assoc,hV]; ring
  have hFar : 8*h*Lfar ≤ 8*h*(B/w) := mul_le_mul_of_nonneg_left
    (hfar.trans (div_le_div_of_nonneg_left hB hw hRN)) (by positivity)
  have hRpow : R^2 ≤ R^3 := by nlinarith only [mul_nonneg (sq_nonneg R) (sub_nonneg.2 hR₁)]
  have hVert₀ : Real.sqrt ((C/n)/R^3)*R ≤ Real.sqrt (C/n) := by
    calc
      _ = Real.sqrt (((C/n)/R^3)*R^2) := by
        rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hR.le]
      _ ≤ _ := Real.sqrt_le_sqrt (by
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ (by positivity)).2
          (mul_le_mul_of_nonneg_left hRpow (by positivity)))
  have hwN : w ≤ Real.sqrt n := Real.sqrt_le_sqrt (by
    exact (mul_le_mul_of_nonneg_left hq₁ hn.le).trans_eq (mul_one _))
  have hVert : 2*J*Real.sqrt ((C/n)/R^3)*L₀ ≤ 2*J*Real.sqrt C*(B/w) := by
    calc
      _ ≤ 2*J*Real.sqrt ((C/n)/R^3)*(B*R) :=
        mul_le_mul_of_nonneg_left h₀ (by positivity)
      _ = 2*J*(Real.sqrt ((C/n)/R^3)*R)*B := by ring
      _ ≤ 2*J*Real.sqrt (C/n)*B := by gcongr
      _ = 2*J*(Real.sqrt C/Real.sqrt n)*B := by rw [Real.sqrt_div hC]
      _ ≤ 2*J*(Real.sqrt C/w)*B := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (8*(B/w)+4*Real.sqrt C*(B/w)+16*Real.sqrt C*(B/w)+
      8*h*(B/w)+2*J*Real.sqrt C*(B/w))/(2*Real.pi) := by
        exact div_le_div_of_nonneg_right
          (add_le_add (add_le_add (add_le_add (add_le_add hLow hMid₂) hMid₁) hFar) hVert)
          (by positivity)
    _ = _ := by change _ = _/(2*Real.pi*w); ring

end LevyProbe
