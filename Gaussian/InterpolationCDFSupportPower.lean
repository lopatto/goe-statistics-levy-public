module

public import Gaussian.InterpolationCDFPowerRate

/-! The support exponent can be chosen independently of the local density ceiling. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The density ceiling changes the dimension threshold while the
polynomial high-height cap depends on the support exponent alone. -/
theorem eventually_interpolationAbsoluteCDF_error_le_of_polynomial_support
    {A U W σ ε : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hσ : 0 < σ) (hσε : σ < ε)
    (p : ℕ) (hpA : A+2 ≤ (p : ℝ)) (hp4 : 4 ≤ (p : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ R ≤ (n : ℝ)^A+(n : ℝ)^2+1,
      let N := (n : ℝ)
      let η := N^(σ-1)
      let B := W*N^σ/N
      let Y := N^p
      4*η*(2*U+B/η)+3*(B/Real.pi)*Real.log (Y/η)+
        (2*R+s/Y)/(Real.pi*Y)+s/(2*Real.pi*Y^2) ≤ N^(ε-1) := by
  let ε' := (σ+ε)/2
  have hσ' : σ < ε' := by unfold ε'; linarith only [hσε]
  have hε' : ε' < ε := by unfold ε'; linarith only [hσε]
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := ((tendsto_rpow_neg_atTop (sub_pos.mpr hε')).comp hCast).eventually_le_const
    (by norm_num : 0 < (1/2 : ℝ))
  have hU₀ := ((tendsto_rpow_neg_atTop (sub_pos.mpr hσε)).const_mul (8*U)).comp hCast
  simp only [mul_zero] at hU₀
  filter_upwards [eventually_interpolationAbsoluteCDF_error_le_rpow (U := 0) hA le_rfl hW
    (by simpa only [mul_zero]) hσ hσ' p hpA hp4,
    eventually_ge_atTop (1 : ℕ),hL,hU₀.eventually_le_const (by norm_num : 0 < (1/2 : ℝ))]
    with n hBase hn hL hU
  intro s hs R hR N η B Y
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have h₁ : N^(ε'-1) ≤ (1/2)*N^(ε-1) := by
    have hL' : N^(ε'-ε) ≤ 1/2 := by
      simpa only [N,Function.comp_apply,neg_sub] using hL
    have h := mul_le_mul_of_nonneg_right hL' (Real.rpow_nonneg hN.le (ε-1))
    rwa [← Real.rpow_add hN,show ε'-ε+(ε-1) = ε'-1 by ring] at h
  have h₂ : 8*η*U ≤ (1/2)*N^(ε-1) := by
    have hU' : 8*U*N^(σ-ε) ≤ 1/2 := by
      simpa only [N,Function.comp_apply,neg_sub] using hU
    have h := mul_le_mul_of_nonneg_right hU' (Real.rpow_nonneg hN.le (ε-1))
    rw [mul_assoc,← Real.rpow_add hN,show σ-ε+(ε-1) = σ-1 by ring] at h
    exact (show 8*η*U = 8*U*N^(σ-1) by unfold η; ring).le.trans h
  have h := hBase s hs R hR
  change 4*η*(2*0+B/η)+3*(B/Real.pi)*Real.log (Y/η)+
    (2*R+s/Y)/(Real.pi*Y)+s/(2*Real.pi*Y^2) ≤ N^(ε'-1) at h
  linarith only [h,h₁,h₂]

end LevyProbe
