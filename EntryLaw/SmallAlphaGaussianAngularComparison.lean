module

public import EntryLaw.SmallAlphaGaussianAngular
public import EntryLaw.RemovalLaw

/-! `zgamma`: combine the Gaussian, centered minor, and rank contributions
for the original removed matrix and the independent Gaussian row. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- The centered minor input needed for the angular empirical comparison. -/
def SmallAlphaMinorAngularConcentration (α s : ℝ) (hα : α ∈ Ioo 0 2) (hs : 0 < s)
    (p : RemovalCutoff α) (law : EntryLaw α) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (i : Fin n) (E η : ℝ) (hη : 0 < η),
    let Q := removedLawAtCutoff p law n
    let U := fun x => angularMinorEmpirical (half_pos hα.1) (by linarith [hα.2]) hs x i E η hη
    Q.real {x | C*(Real.log n/Real.sqrt n)^s*η^(-α/2) < ‖U x-(∫ y, U y ∂Q)‖} ≤
      C*Real.exp (-(Real.log n)^2/C)

private theorem stronglyMeasurable_angularMinorEmpirical {β s : ℝ} (hβ : 0 < β)
    (hβ₁ : β < 1) (hs : 0 < s) {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    StronglyMeasurable (fun x : UpperEntries n => angularMinorEmpirical hβ hβ₁ hs x i E η hη) := by
  let c := (n : ℝ)⁻¹ • cavityAngularPower hβ hβ₁ hs
    (rotatedDiagonalResolvent (zeroSites (0 : UpperEntries n) {i}) i E η hη)
  have h (x : UpperEntries n) : angularMinorEmpirical hβ hβ₁ hs x i E η hη =
      angularDiagonalEmpirical hβ hβ₁ hs (zeroSites x {i}) E η hη-c := by
    simp only [angularMinorEmpirical,c,rotatedDiagonalResolvent_zeroSites_pivot_eq x 0 i E η hη]
  simp_rw [h]
  exact ((stronglyMeasurable_angularDiagonalEmpirical hβ hβ₁ hs n E η hη).comp_measurable
    (measurable_zeroSites {i})).sub stronglyMeasurable_const

/-- The Gaussian argument stays close to the full expected angular profile
given concentration of the centered active minor. The Gaussian and
rank terms are for the actual independent product and actual removed law. -/
theorem eventually_gaussianAngularMinorProfile_near_full_of_minor_concentration {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : 0 < s) (hsβ : s < α/2) (p : RemovalCutoff α) (law : EntryLaw α)
    (hMinor : SmallAlphaMinorAngularConcentration α s hα hs p law) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (i j : Fin n) (E η : ℝ) (hη : 0 < η),
      let P := Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)
      let Q := removedLawAtCutoff p law n
      let Γ := Real.Gamma (1-α/2)
      let γ := Γ • ∫ x, cavityAngularPower (half_pos hα.1) (by linarith [hα.2]) hs
        (rotatedDiagonalResolvent x j E η hη) ∂Q
      (P.prod Q).real {gx | C*(Real.log n/Real.sqrt n)^s*η^(-α/2) ≤
        ‖gaussianAngularMinorProfile hα hs gx.2 i E η hη gx.1-γ‖} ≤ C*Real.exp (-(Real.log n)^2/C) := by
  obtain ⟨D,hD,hGaussian⟩ := eventually_gaussianAngularMinorProfile_near_minor hα hs hsβ
  obtain ⟨B,hB,hM⟩ := hMinor
  let β := α/2
  let Γ := Real.Gamma (1-β)
  let K := 18+32*β
  let C := max (D+B) (D+Γ*B+Γ*K+1)
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (by dsimp only [β]; linarith [hα.2])
  have hβ : 0 < β := half_pos hα.1
  have hK : 0 < K := add_pos (by norm_num) (mul_pos (by norm_num) hβ)
  have hβ₁ : β < 1 := by dsimp only [β]; linarith [hα.2]
  have hC : 0 < C := (add_pos hD hB).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [hGaussian,hM,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with n hGauss hM hLog hN
  intro i j E η hη P Q Γ' γ
  let W := (Real.log n/Real.sqrt n)^s*η^(-β)
  let U (x : UpperEntries n) := angularMinorEmpirical hβ hβ₁ hs x i E η hη
  let R := Γ • ∫ x, U x ∂Q
  let Z (gx : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) :=
    gaussianAngularMinorProfile hα hs gx.2 i E η hη gx.1
  let S : Set (({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) :=
    {gx | D*W < ‖Z gx-Γ • U gx.2‖}
  let T : Set (UpperEntries n) := {x | B*W < ‖U x-(∫ y, U y ∂Q)‖}
  have hn : 0 < n := Nat.succ_le_iff.mp hN
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hL : 1 ≤ Real.log n := hLog
  have hW : 0 < W := by dsimp only [W]; positivity
  have hS : (P.prod Q).real S ≤ D*Real.exp (-(Real.log n)^2/D) := by
    simpa only [P,S,W,β,U,Z,Γ,mul_assoc,neg_div] using hGauss Q i E η hη
  have hT : Q.real T ≤ B*Real.exp (-(Real.log n)^2/B) := by
    simpa only [Q,T,W,β,U,mul_assoc,neg_div] using hM i E η hη
  have hTM : MeasurableSet T := measurableSet_lt measurable_const
    ((stronglyMeasurable_angularMinorEmpirical hβ hβ₁ hs i E η hη).sub stronglyMeasurable_const).norm.measurable
  have hT' : (P.prod Q).real (Prod.snd ⁻¹' T) ≤ B*Real.exp (-(Real.log n)^2/B) := by
    have hMap : (P.prod Q).map Prod.snd = Q := (measurePreserving_snd : MeasurePreserving Prod.snd (P.prod Q) Q).map_eq
    rw [← map_measureReal_apply measurable_snd hTM,hMap]
    exact hT
  have hRank : ‖R-γ‖ ≤ Γ*K*W := by
    let μ := (scaledEntryLaw law n).map (middlePart ((n : ℝ)^(-p.ν)))
    have hμ : Measurable (middlePart ((n : ℝ)^(-p.ν))) := by
      unfold middlePart
      exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
    let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hμ.aemeasurable).2 inferInstance
    have hQ : Q = Measure.pi (fun _ : UpperIndex n => μ) := removedLawAtCutoff_eq_pi_map p law n
    have hRank₀ := norm_integral_angularMinorEmpirical_sub_entry_le hβ hβ₁ hs hsβ μ i j E η hη
    change ‖Γ • (∫ x, U x ∂Q)-Γ • (∫ x, cavityAngularPower hβ hβ₁ hs
      (rotatedDiagonalResolvent x j E η hη) ∂Q)‖ ≤ _
    rw [← smul_sub Γ (∫ x, U x ∂Q) (∫ x, cavityAngularPower hβ hβ₁ hs
      (rotatedDiagonalResolvent x j E η hη) ∂Q),norm_smul,Real.norm_eq_abs,abs_of_pos hΓ,hQ]
    refine (mul_le_mul_of_nonneg_left hRank₀ hΓ.le).trans ?_
    have hNscale : (n : ℝ)⁻¹ ≤ Real.log n/Real.sqrt n := by
      calc
        _ ≤ (Real.sqrt n)⁻¹ := (inv_le_inv₀ hn' (Real.sqrt_pos.mpr hn')).mpr
          (Real.sqrt_le_self_iff.mpr (Or.inr hn₁))
        _ ≤ _ := by simpa only [one_div] using div_le_div_of_nonneg_right hL (Real.sqrt_nonneg (n : ℝ))
    have hP : (n : ℝ)^(-s) ≤ (Real.log n/Real.sqrt n)^s := by
      rw [Real.rpow_neg_eq_inv_rpow]
      exact Real.rpow_le_rpow (inv_nonneg.mpr hn'.le) hNscale hs.le
    calc
      _ = Γ*K*((n : ℝ)^(-s)*η^(-β)) := by dsimp only [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hη.le _)) (mul_nonneg hΓ.le hK.le)
  have hSub : {gx | C*W ≤ ‖Z gx-γ‖} ⊆ S ∪ (Prod.snd ⁻¹' T) := by
    intro gx hx
    by_contra h
    have h₁ : ‖Z gx-Γ • U gx.2‖ ≤ D*W := le_of_not_gt (fun h' => h (Or.inl h'))
    have h₂ : ‖U gx.2-(∫ y, U y ∂Q)‖ ≤ B*W := le_of_not_gt (fun h' => h (Or.inr h'))
    have h₂' : ‖Γ • U gx.2-R‖ ≤ Γ*(B*W) := by
      change ‖Γ • U gx.2-Γ • (∫ y, U y ∂Q)‖ ≤ _
      rw [← smul_sub Γ (U gx.2) (∫ y, U y ∂Q),norm_smul,Real.norm_eq_abs,abs_of_pos hΓ]
      exact mul_le_mul_of_nonneg_left h₂ hΓ.le
    have hSum : ‖Z gx-γ‖ ≤ (D+Γ*B+Γ*K)*W := by
      rw [show Z gx-γ = (Z gx-Γ • U gx.2)+(Γ • U gx.2-R)+(R-γ) by abel]
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂')) hRank)).trans_eq (by ring)
    have hLess : (D+Γ*B+Γ*K)*W < C*W :=
      mul_lt_mul_of_pos_right ((lt_add_one _).trans_le (le_max_right _ _)) hW
    exact (show C*W ≤ ‖Z gx-γ‖ from hx).not_gt (hSum.trans_lt hLess)
  have hCDB : D+B ≤ C := le_max_left _ _
  have hD' : D ≤ C := (le_add_of_nonneg_right hB.le).trans hCDB
  have hB' : B ≤ C := (le_add_of_nonneg_left hD.le).trans hCDB
  have hExp {d : ℝ} (hd : 0 < d) (hdC : d ≤ C) : Real.exp (-(Real.log n)^2/d) ≤ Real.exp (-(Real.log n)^2/C) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg (Real.log n)) hd hdC)
  have hFinal : (P.prod Q).real {gx | C*W ≤ ‖Z gx-γ‖} ≤ C*Real.exp (-(Real.log n)^2/C) := by
    calc
      _ ≤ (P.prod Q).real (S ∪ (Prod.snd ⁻¹' T)) := measureReal_mono hSub
      _ ≤ (P.prod Q).real S+(P.prod Q).real (Prod.snd ⁻¹' T) := measureReal_union_le _ _
      _ ≤ D*Real.exp (-(Real.log n)^2/D)+B*Real.exp (-(Real.log n)^2/B) := add_le_add hS hT'
      _ ≤ D*Real.exp (-(Real.log n)^2/C)+B*Real.exp (-(Real.log n)^2/C) := add_le_add
        (mul_le_mul_of_nonneg_left (hExp hD hD') hD.le) (mul_le_mul_of_nonneg_left (hExp hB hB') hB.le)
      _ = (D+B)*Real.exp (-(Real.log n)^2/C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCDB (Real.exp_nonneg _)
  simpa only [Z,W,β,mul_assoc,neg_div] using hFinal

end LevyProbe
