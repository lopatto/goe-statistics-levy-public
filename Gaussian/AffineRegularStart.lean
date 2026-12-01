module

public import Gaussian.GOEFlow
public import Gaussian.ResolventScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform regularity after the density-matching affine change of coordinates. -/

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped Topology

namespace LevyProbe

/-- `universalityperturbation2`: recentering inside the old regular
rectangle and scaling by a factor in a fixed positive interval gives an
actual diagonal regular start with a uniform bound and height cap one. -/
theorem exists_regularAt_centeredDiagonal_scale_uniform {A aLo aHi high : ℝ}
    (hA : 1 < A) (haLo : 0 < aLo) (hHigh : 0 < high) :
    ∃ B > 1, ∀ {n : ℕ} {x : UpperEntries n} {E₀ R₀ b R low a : ℝ},
      RegularAt x E₀ R₀ low high A → 1+|b| ≤ (n : ℝ) → aHi ≤ (n : ℝ) → low ≤ high →
      aLo ≤ a → a ≤ aHi → Icc (b-R) (b+R) ⊆ Icc (E₀-R₀) (E₀+R₀) →
      RegularAt (a • centeredDiagonalEntries b x) 0 (a*R) (a*low) 1 B := by
  let B₀ := max (A+1) (A/(aLo*high))
  let B := max (B₀+1) (max (aHi*B₀) (B₀/aLo))
  have hB₀A : A+1 ≤ B₀ := le_max_left _ _
  have hB₀ : 1 < B₀ := by linarith only [hA,hB₀A]
  have hB₀p := zero_lt_one.trans hB₀
  have hB₁ : B₀+1 ≤ B := le_max_left _ _
  have hB : 1 < B := by linarith only [hB₀,hB₁]
  refine ⟨B, hB, ?_⟩
  intro n x E₀ R₀ b R low a hReg hnCenter hnScale hLow ha₀ ha₁ hRegion
  have ha := haLo.trans_le ha₀
  have hNp : 0 < (n : ℝ) := by linarith only [hnCenter, abs_nonneg b]
  have hN₁ : 1 ≤ (n : ℝ) := (le_add_of_nonneg_right (abs_nonneg b)).trans hnCenter
  have hRestricted : RegularAt x b R low high A :=
    ⟨hReg.1,hReg.2.1, fun E η h => hReg.2.2 E η ⟨hRegion h.1,h.2⟩⟩
  have hRatio : (1/a)/high*A ≤ B₀ := by
    calc
      _ = A/(a*high) := by ring
      _ ≤ A/(aLo*high) := div_le_div_of_nonneg_left (zero_lt_one.trans hA).le
        (mul_pos haLo hHigh) (mul_le_mul_of_nonneg_right ha₀ hHigh.le)
      _ ≤ _ := le_max_right _ _
  have hCent := regularAt_centeredDiagonalEntries hRestricted hnCenter hHigh
    (one_div_pos.mpr ha) hLow hB₀A hRatio
  have hBLower : 1/B ≤ (1/B₀)/a := by
    have hScale : B₀*a ≤ B := by
      rw [mul_comm B₀]
      exact (mul_le_mul_of_nonneg_right ha₁ hB₀p.le).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    rw [show (1/B₀)/a = 1/(B₀*a) by ring]
    exact one_div_le_one_div_of_le (mul_pos hB₀p ha) hScale
  have hBUpper : B₀/a ≤ B :=
    (div_le_div_of_nonneg_left hB₀p.le haLo ha₀).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hNorm : a*‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (symmetricFill (centeredDiagonalEntries b x))‖ ≤ Real.rpow n B := by
    calc
      _ ≤ a*(n : ℝ)^B₀ := mul_le_mul_of_nonneg_left hCent.2.1 ha.le
      _ ≤ (n : ℝ)*(n : ℝ)^B₀ := mul_le_mul_of_nonneg_right (ha₁.trans hnScale) (Real.rpow_nonneg hNp.le _)
      _ = (n : ℝ)^(B₀+1) := by
        rw [mul_comm, Real.rpow_add hNp B₀ 1, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN₁ hB₁
  have hScaled := regularAt_scale_restrict (centeredDiagonalEntries b x) (E₁ := 0) (R := R)
    hCent ha hB (subset_rfl) hBLower hBUpper hNorm
  simpa only [mul_zero, one_div, mul_inv_cancel₀ ha.ne'] using hScaled

/-- `universalityperturbation2`: the original lower scale, bulk gap and
variance-time bounds survive the square-time substitution of the affine
chart, with any fixed smaller exponent. -/
theorem eventually_affine_variance_corridor {aLo δ δ' : ℝ}
    (haLo : 0 < aLo) (hδ : δ' < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ a g G s : ℝ, aLo ≤ a →
      (n : ℝ)^(δ-1) ≤ g → (n : ℝ)^(2*δ)*g < G^2 →
      (n : ℝ)^δ*g ≤ s → s ≤ (n : ℝ)^(-δ)*G^2 →
      (n : ℝ)^(δ'-1) ≤ a*g ∧ (n : ℝ)^(2*δ')*(a*g) < (a*G)^2 ∧
        (n : ℝ)^δ'*(a*g) ≤ a^2*s ∧ a^2*s ≤ (n : ℝ)^(-δ')*(a*G)^2 := by
  have hN := (tendsto_rpow_neg_atTop (sub_pos.mpr hδ)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hSmall := hN.eventually_lt_const haLo
  filter_upwards [eventually_ge_atTop (1 : ℕ),hSmall] with n hn hSmall_n
  intro a g G s ha₀ hg hGap hsLo hsHi
  let N := (n : ℝ)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hNp : 0 < N := zero_lt_one.trans_le hN₁
  have ha := haLo.trans_le ha₀
  have hg₀ := (Real.rpow_pos_of_pos hNp _).trans_le hg
  have hAbsorb : N^(δ'-δ) ≤ a := by
    have hEq : -(δ-δ') = δ'-δ := by ring
    change N^(-(δ-δ')) < aLo at hSmall_n
    rw [hEq] at hSmall_n
    exact hSmall_n.le.trans ha₀
  have hAbsorb₂ : N^(2*(δ'-δ)) ≤ a :=
    (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hδ])).trans hAbsorb
  have hPow (q q' : ℝ) : N^q' = N^(q'-q)*N^q := by
    rw [← Real.rpow_add hNp, sub_add_cancel]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hPow (δ-1) (δ'-1), show (δ'-1)-(δ-1) = δ'-δ by ring]
    exact mul_le_mul hAbsorb hg (Real.rpow_nonneg hNp.le _) ha.le
  · rw [hPow (2*δ) (2*δ'), show 2*δ'-2*δ = 2*(δ'-δ) by ring]
    calc
      _ ≤ a^2*((n : ℝ)^(2*δ)*g) := by
        have h := mul_le_mul_of_nonneg_right hAbsorb₂
          (mul_nonneg ha.le (mul_nonneg (Real.rpow_nonneg hNp.le (2*δ)) hg₀.le))
        convert h using 1 <;> ring
      _ < _ := (mul_lt_mul_of_pos_left hGap (sq_pos_of_pos ha)).trans_eq (by rw [mul_pow])
  · rw [hPow δ δ']
    calc
      _ ≤ a^2*((n : ℝ)^δ*g) := by
        have h := mul_le_mul_of_nonneg_right hAbsorb
          (mul_nonneg ha.le (mul_nonneg (Real.rpow_nonneg hNp.le δ) hg₀.le))
        convert h using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsLo (sq_nonneg a)
  · calc
      _ ≤ a^2*((n : ℝ)^(-δ)*G^2) := mul_le_mul_of_nonneg_left hsHi (sq_nonneg a)
      _ = (n : ℝ)^(-δ)*(a*G)^2 := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hδ])) (sq_nonneg _)

end LevyProbe
