module

public import EntryLaw.SmallAlphaGammaNorm
public import EntryLaw.SmallAlphaZgamma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A common good event for the weighted angular concentration and positivity. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- The angular error scale at the smallest permitted height. -/
theorem smallAlphaAngularScale_le {α s ε η : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (hHeight : (n : ℝ)^(ε-s/α) ≤ η) :
    1/((n : ℝ)^(s/2)*η^(α/2)) ≤ (n : ℝ)^(-(α*ε/2)) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA : 0 < (n : ℝ)^(s/2) := Real.rpow_pos_of_pos hN _
  have hB : 0 < (n : ℝ)^(ε-s/α) := Real.rpow_pos_of_pos hN _
  have hC : 0 < ((n : ℝ)^(ε-s/α))^(α/2) := Real.rpow_pos_of_pos hB _
  calc
    _ ≤ 1/((n : ℝ)^(s/2)*((n : ℝ)^(ε-s/α))^(α/2)) :=
      one_div_le_one_div_of_le (mul_pos hA hC)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB.le hHeight (half_pos hα).le) hA.le)
    _ = _ := by
      rw [← Real.rpow_mul hN.le,← Real.rpow_add hN,one_div,← Real.rpow_neg hN.le]
      congr 1
      field_simp [hα.ne']
      ring

/-- Polynomial-logarithmic multiples of the angular scale are eventually
as small as any fixed positive threshold throughout the source corridor. -/
theorem eventually_smallAlphaAngularScale_lt {α s ε d : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hd : 0 < d) (C k : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, (n : ℝ)^(ε-s/α) ≤ η →
      C*(Real.log n)^k/((n : ℝ)^(s/2)*η^(α/2)) < d := by
  have hExp : 0 < α*ε/2 := half_pos (mul_pos hα hε)
  have h := (((isLittleO_log_rpow_rpow_atTop k hExp).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul C)
  simp only [mul_zero] at h
  filter_upwards [h.eventually_lt_const hd,eventually_ge_atTop (1 : ℕ)] with n hN hn
  intro η hHeight
  have h₀ : 0 < n := Nat.succ_le_iff.mp hn
  have hL := Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)) k
  calc
    _ = C*(Real.log n)^k*(1/((n : ℝ)^(s/2)*η^(α/2))) := by ring
    _ ≤ C*(Real.log n)^k*(n : ℝ)^(-(α*ε/2)) :=
      mul_le_mul_of_nonneg_left (smallAlphaAngularScale_le hα h₀ hHeight) (mul_nonneg hC hL)
    _ < d := by
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
      simpa only [Function.comp_apply,div_eq_mul_inv,mul_assoc] using hN

/-- A simultaneous good event for all normalized angles. Its numeric
radius is exactly the radius in the Gaussian concentration estimate. -/
theorem eventually_gaussianAngularMinor_good {α s ε : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : 0 < s) (hsβ : s < α/2) (hε : 0 < ε) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C d K : ℝ, 0 < C ∧ 0 < d ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (i j : Fin n) (E η : ℝ) (hη : 0 < η),
      (n : ℝ)^(ε-s/α) ≤ η →
      let P := Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)
      let Q := removedLawAtCutoff p law n
      let β := α/2
      let Γ := Real.Gamma (1-β)
      let γ := Γ • ∫ x, cavityAngularPower (half_pos hα.1) (by linarith [hα.2]) hs
        (rotatedDiagonalResolvent x j E η hη) ∂Q
      let Z (gx : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) :=
        gaussianAngularMinorProfile hα hs gx.2 i E η hη gx.1
      let e := C*(Real.log n)^s/((n : ℝ)^(s/2)*η^(α/2))
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^β ∂Q) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂Q) ≤ ε⁻¹ →
      ‖γ‖ ≤ K ∧ (∀ a : AngularSegment, 2*d ≤ (γ.1 a).re) ∧
      (P.prod Q).real {gx | e ≤ ‖Z gx-γ‖} ≤ C*Real.exp (-(Real.log n)^2/C) ∧
      (∀ gx, ‖Z gx-γ‖ < e → ‖Z gx‖ ≤ K+d ∧ (∀ a : AngularSegment, d ≤ ((Z gx).1 a).re)) := by
  obtain ⟨C,hC,h⟩ := eventually_zgamma hα hs hsβ p law
  let β := α/2
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp only [β]; linarith [hα.2]
  let Γ := Real.Gamma (1-β)
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)
  let c := Real.cos (Real.pi*β/2)
  have hc : 0 < c := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith [mul_pos Real.pi_pos hβ]
    · nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hβ₁)]
  let d := Γ*c*ε/2
  have hd : 0 < d := half_pos (mul_pos (mul_pos hΓ hc) hε)
  let K := Γ*max 1 (2*β)*ε^(-β/2)
  have hK : 0 < K := mul_pos (mul_pos hΓ (zero_lt_one.trans_le (le_max_left _ _))) (Real.rpow_pos_of_pos hε _)
  refine ⟨C,d,K,hC,hd,hK,?_⟩
  filter_upwards [h,eventually_smallAlphaAngularScale_lt hα.1 hε hd C s hC.le] with n h hn
  intro i j E η hη hHeight P Q β' Γ' γ Z e hLower hUpper
  have hNorm := norm_angularDiagonalMean_le_of_second_moment hβ hβ₁ hs Q j E η hη hUpper
  have hMean (a : AngularSegment) : 2*d ≤ (γ.1 a).re := by
    have hD : 2*d = Γ*c*ε := by dsimp only [d]; ring
    rw [hD]
    exact (angularDiagonalMean_re_lower_on_segment hβ hβ₁ hs hε Q j E η hη hLower a).2
  have hRate : e < d := hn η hHeight
  refine ⟨hNorm,hMean,h i j E η hη,?_⟩
  intro gx hG
  have hD : ‖Z gx-γ‖ < d := hG.trans hRate
  have hN : ‖Z gx‖ ≤ K+d := by
    calc
      _ = ‖(Z gx-γ)+γ‖ := by rw [sub_add_cancel]
      _ ≤ ‖Z gx-γ‖+‖γ‖ := norm_add_le _ _
      _ ≤ d+K := add_le_add hD.le hNorm
      _ = _ := add_comm _ _
  refine ⟨hN,fun a => ?_⟩
  have hVal : ‖(γ-Z gx).1 a‖ ≤ ‖Z gx-γ‖ := by
    rw [norm_sub_rev]
    exact ((γ-Z gx).1.norm_coe_le_norm a).trans (le_max_left _ _)
  have hRe := (Complex.re_le_norm ((γ-Z gx).1 a)).trans hVal
  change ((γ.1 a)-(Z gx).1 a).re ≤ _ at hRe
  rw [Complex.sub_re] at hRe
  linarith [hMean a]

end LevyProbe
