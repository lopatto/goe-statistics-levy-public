module

public import Local.SmallSpectralVariation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Translate the angular stability estimate back to the hypotheses of the cavity estimate. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- Evaluation at the center of the normalized segment, followed by real part. -/
def smallAngularMidpoint : AngularProfilePair →L[ℝ] ℝ :=
  Complex.reCLM.comp ((angularProfileValueEval ⟨1/2,by constructor <;> norm_num⟩).restrictScalars ℝ)

theorem abs_smallAngularMidpoint_le (F : AngularProfilePair) : |smallAngularMidpoint F| ≤ ‖F‖ :=
  (Complex.abs_re_le_norm (F.1 _)).trans ((F.1.norm_coe_le_norm _).trans (le_max_left _ _))

/-- `expectationgamma`: the central value is exactly the fractional imaginary
moment in the condition of the cavity estimate. -/
theorem smallAngularMidpoint_smallAngularMean {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hs : 0 < s) {n : ℕ} (P : Measure (UpperEntries n)) [IsFiniteMeasure P]
    (j : Fin n) (E η : ℝ) (hη : 0 < η) :
    smallAngularMidpoint (smallAngularMean hβ hβ₁ hs P j E η hη) =
      Real.Gamma (1-β)*(∫ x, ((diagonalResolvent x j E η).im)^β ∂P) := by
  let F (x : UpperEntries n) := cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη)
  have hF : Integrable F P := integrable_cavityAngularPower_diagonal hβ hβ₁ hs P j E η hη
  change smallAngularMidpoint (Real.Gamma (1-β) • (∫ x, F x ∂P)) = _
  rw [map_smul,smul_eq_mul,← smallAngularMidpoint.integral_comp_comm hF]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  let w := diagonalResolvent x j E η
  change (angularPairing (-Complex.I*w) (normalizedAngularDirection (1/2:ℝ)) ^ (β:ℂ)).re = w.im^β
  rw [angularPairing_normalizedAngularDirection]
  have hw : (-Complex.I*w).re = w.im := by simp [Complex.mul_re]
  have hw₀ : 0 ≤ w.im := (diagonalResolvent_im_pos x j E η hη).le
  rw [hw,show (2:ℝ)*(1/2)-1 = 0 by norm_num,mul_zero,Complex.ofReal_zero,mul_zero,add_zero,
    ← Complex.ofReal_cpow hw₀]
  simp

/-- `localsmallalpha`: fixed margins for the weighted and second moment
comparisons give the two moment hypotheses needed at the next mesh point. -/
theorem smallBootstrap_moments_of_near {β s ε : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hs : 0 < s) {n : ℕ} (P : Measure (UpperEntries n)) [IsFiniteMeasure P]
    (j : Fin n) (E η : ℝ) (hη : 0 < η) (Ω : AngularProfilePair) (J c d : ℝ)
    (hΩ : 2*Real.Gamma (1-β)*ε ≤ smallAngularMidpoint Ω)
    (hJ : J ≤ ε⁻¹/2) (hγ : ‖smallAngularMean hβ hβ₁ hs P j E η hη-Ω‖ ≤ c)
    (hJnear : |smallDiagonalSecondMoment P j E η-J| ≤ d)
    (hc : c ≤ Real.Gamma (1-β)*ε) (hd : d ≤ ε⁻¹/2) :
    ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^β ∂P) ∧
      smallDiagonalSecondMoment P j E η ≤ ε⁻¹ := by
  have hΓ : 0 < Real.Gamma (1-β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)
  have hmid := (abs_smallAngularMidpoint_le (smallAngularMean hβ hβ₁ hs P j E η hη-Ω)).trans
    (hγ.trans hc)
  rw [map_sub,smallAngularMidpoint_smallAngularMean hβ hβ₁ hs P j E η hη] at hmid
  have hlow := neg_le_of_abs_le hmid
  have hine : Real.Gamma (1-β)*ε ≤ Real.Gamma (1-β)*(∫ x, ((diagonalResolvent x j E η).im)^β ∂P) :=
    by linarith only [hΩ,hlow]
  exact ⟨le_of_mul_le_mul_left hine hΓ,by linarith only [le_of_abs_le hJnear,hJ,hd]⟩

/-- `localsmallalpha`: a common small neighborhood of the limiting zero branch
moves the stability ball down a mesh column without a modulus for the branch. -/
theorem smallBootstrap_stability_of_near {Ω₀ Ω Ω' γ γ' : AngularProfilePair} {radius : ℝ}
    (hΩ : ‖Ω-Ω₀‖ ≤ radius/8) (hΩ' : ‖Ω'-Ω₀‖ ≤ radius/8)
    (hγ : ‖γ-Ω‖ ≤ radius/4) (hmove : ‖γ'-γ‖ ≤ radius/4) : ‖γ'-Ω'‖ ≤ radius := by
  have h₁ := norm_add_le (γ'-γ) (γ-Ω)
  rw [sub_add_sub_cancel] at h₁
  have h₂ := norm_sub_le (Ω-Ω₀) (Ω'-Ω₀)
  rw [sub_sub_sub_cancel_right] at h₂
  have h₃ := norm_add_le (γ'-Ω) (Ω-Ω')
  rw [sub_add_sub_cancel] at h₃
  linarith only [hΩ,hΩ',hγ,hmove,h₁,h₂,h₃,norm_nonneg (Ω-Ω₀)]

end LevyProbe
