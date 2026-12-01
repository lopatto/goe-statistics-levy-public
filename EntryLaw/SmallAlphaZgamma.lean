module

public import EntryLaw.SmallAlphaMinorAngularConcentration
public import Limiting.AngularPowerScaling

/-! `zgamma` for the actual removal resolvent and independent Gaussian marks. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

private theorem unscaledAngularDiagonalAverage_eq_empirical {n : ℕ} {β s : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s) (E η : ℝ) (hη : 0 < η)
    (x : UpperEntries n) :
    unscaledAngularDiagonalAverage hβ hβ₁ hs E η hη x =
      angularDiagonalEmpirical hβ hβ₁ hs x E η hη := by
  let F (j : Fin n) := cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη)
  unfold unscaledAngularDiagonalAverage angularWeightedAverage angularDiagonalEmpirical
  simp only [one_smul]
  change (n : ℂ)⁻¹ • (∑ j, F j) = (n : ℝ)⁻¹ • (∑ j, F j)
  have hN : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  rw [hN,← Complex.ofReal_inv,ofReal_smul_angularProfilePair]

/-- The true active minor's centered angular average at the `zgamma` scale. -/
theorem smallAlphaMinorAngularConcentration {α s : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : 0 < s) (hsβ : s < α/2) (p : RemovalCutoff α) (law : EntryLaw α) :
    SmallAlphaMinorAngularConcentration α s hα hs p law := by
  have hβ₁ : α/2 < 1 := by linarith [hα.2]
  obtain ⟨D,hD,hDiag⟩ := exists_unscaledAngularDiagonalConcentration (half_pos hα.1) hβ₁ hs hsβ
  refine smallAlphaMinorAngularConcentration_of_diagonal hα hs p law hD ?_
  intro n hn μ hμ E η hη v hv
  let t := v*η^(-α/2)
  have ht : 0 < t := mul_pos hv (Real.rpow_pos_of_pos hη _)
  have hNorm : η^(α/2)*t = v := by
    dsimp only [t]
    rw [show -α/2 = -(α/2) by ring]
    calc
      _ = v*(η^(α/2)*η^(-(α/2))) := by ring
      _ = _ := by rw [← Real.rpow_add hη,add_neg_cancel,Real.rpow_zero,mul_one]
  have h := hDiag hn (Measure.pi μ) E η hη
    (angularDiagonalScalarTail_of_upper_product hn μ E η hη) ht
  dsimp only at h
  rw [hNorm] at h
  simpa only [t, unscaledAngularDiagonalAverage_eq_empirical] using h

/-- `zgamma`: the genuine Gaussian-marked minor is uniformly close to the
expected full angular profile, with the manuscript's logarithmic scale. -/
theorem eventually_zgamma {α s : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : 0 < s) (hsβ : s < α/2) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (i j : Fin n) (E η : ℝ) (hη : 0 < η),
      let P := Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)
      let Q := removedLawAtCutoff p law n
      let Γ := Real.Gamma (1-α/2)
      let γ := Γ • ∫ x, cavityAngularPower (half_pos hα.1) (by linarith [hα.2]) hs
        (rotatedDiagonalResolvent x j E η hη) ∂Q
      (P.prod Q).real {gx | C*(Real.log n)^s/((n : ℝ)^(s/2)*η^(α/2)) ≤
        ‖gaussianAngularMinorProfile hα hs gx.2 i E η hη gx.1-γ‖} ≤ C*Real.exp (-(Real.log n)^2/C) := by
  obtain ⟨C,hC,h⟩ := eventually_gaussianAngularMinorProfile_near_full_of_minor_concentration hα hs hsβ
    p law (smallAlphaMinorAngularConcentration hα hs hsβ p law)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1 : ℕ)] with n h hN
  intro i j E η hη
  have hN₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hLog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hN)
  have hRate : C*(Real.log n)^s/((n : ℝ)^(s/2)*η^(α/2)) = C*(Real.log n/Real.sqrt n)^s*η^(-α/2) := by
    rw [Real.div_rpow hLog (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul hN₀.le,
      show (1/2 : ℝ)*s = s/2 by ring,neg_div,Real.rpow_neg hη.le,div_eq_mul_inv,mul_inv,div_eq_mul_inv]
    ring
  simpa only [hRate] using h i j E η hη

end LevyProbe
