module

public import EntryLaw.SmallAlphaAngularMinorLaw
public import Limiting.FrozenAngularConcentration
public import Limiting.WeightedGaussianAngularProfile
public import Local.ConditionalProduct
import EntryLaw.WeightedGaussian

/-! The actual Gaussian-weighted angular profile for the active single-deletion minor. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

theorem ofReal_smul_angularProfilePair (t : ℝ) (F : AngularProfilePair) : (t : ℂ) • F = t • F := by
  apply Prod.ext
  all_goals
    ext x
    rfl

/-- The typed angular coefficients of the true active minor. -/
def angularMinorProfileCoefficients {α s : ℝ} (hα : α ∈ Ioo 0 2) (hs : 0 < s)
    {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (j : {j : Fin n // j ≠ i}) : AngularProfilePair :=
  cavityAngularPower (half_pos hα.1) (by linarith [hα.2]) hs
    (rotatedDiagonalResolvent (zeroSites x {i}) j E η hη)

/-- `z`: Gaussian absolute-power weights, normalized by their exact mean.
The sum is over the active sites but its denominator is the original size. -/
def gaussianAngularMinorProfile {α s : ℝ} (hα : α ∈ Ioo 0 2) (hs : 0 < s)
    {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (g : {j : Fin n // j ≠ i} → ℝ) : AngularProfilePair :=
  normalizedGaussianAngularProfilePair hα.1 (by linarith [hα.2]) (r := 1-α/2+s)
    (by linarith [hα.2]) (by linarith) n
    (fun j : {j : Fin n // j ≠ i} => rotatedDiagonalResolvent (zeroSites x {i}) j E η hη) g

private theorem gaussianAngularMinorProfile_eq_weighted {α s : ℝ} (hα : α ∈ Ioo 0 2) (hs : 0 < s)
    {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (g : {j : Fin n // j ≠ i} → ℝ) :
    let m := ∫ y : ℝ, |y|^α ∂gaussianReal 0 1
    gaussianAngularMinorProfile hα hs x i E η hη g =
      (Real.Gamma (1-α/2)/m) • angularWeightedAverage n
        (angularMinorProfileCoefficients hα hs x i E η hη) (fun j => ((|g j|^α : ℝ) : ℂ)) := by
  intro m
  let J := {j : Fin n // j ≠ i}
  let F := angularMinorProfileCoefficients hα hs x i E η hη
  let Γ := Real.Gamma (1-α/2)
  have hInner : (∑ j : J, (normalizedGaussianPowerWeight α (g j) : ℂ) • F j) =
      ((m : ℂ)⁻¹) • ∑ j : J, ((|g j|^α : ℝ) : ℂ) • F j := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]
    congr 1
    change ((|g j|^α/m : ℝ) : ℂ) = (m : ℂ)⁻¹ * ((|g j|^α : ℝ) : ℂ)
    rw [Complex.ofReal_div,div_eq_mul_inv,mul_comm]
  change ((Γ/(n : ℝ) : ℝ) : ℂ) • (∑ j : J, (normalizedGaussianPowerWeight α (g j) : ℂ) • F j) = _
  rw [hInner,smul_smul]
  unfold angularWeightedAverage
  let Y := ∑ j : J, ((|g j|^α : ℝ) : ℂ) • F j
  change (((Γ/(n : ℝ) : ℝ) : ℂ)*(m : ℂ)⁻¹) • Y = (Γ/m) • ((n : ℂ)⁻¹ • Y)
  rw [← ofReal_smul_angularProfilePair (Γ/m) ((n : ℂ)⁻¹ • Y),smul_smul]
  congr 1
  simp only [div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

/-- With the matrix entries fixed, averaging the Gaussian marks gives precisely
`Γ(1−α/2)` times the active empirical profile. -/
theorem integral_gaussianAngularMinorProfile_eq_minor {α s : ℝ} (hα : α ∈ Ioo 0 2) (hs : 0 < s)
    {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    (∫ g, gaussianAngularMinorProfile hα hs x i E η hη g
      ∂Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)) =
      Real.Gamma (1-α/2) • angularMinorEmpirical (half_pos hα.1) (by linarith [hα.2]) hs x i E η hη := by
  unfold gaussianAngularMinorProfile
  rw [integral_normalizedGaussianAngularProfilePair,angularMinorEmpirical_eq_sum_nonpivot]
  have hP : α/2 < 1 := by linarith [hα.2]
  let F (j : {j : Fin n // j ≠ i}) := cavityAngularPower (half_pos hα.1) hP hs
    (rotatedDiagonalResolvent (zeroSites x {i}) j E η hη)
  change ((Real.Gamma (1-α/2)/(n : ℝ) : ℝ) : ℂ) • (∑ j, F j) =
    Real.Gamma (1-α/2) • ((n : ℝ)⁻¹ • ∑ j, F j)
  rw [ofReal_smul_angularProfilePair,smul_smul,div_eq_mul_inv]

/-- Subtracting the minor mean centers each Gaussian mark exactly. -/
theorem gaussianAngularMinorProfile_sub_mean {α s : ℝ} (hα : α ∈ Ioo 0 2) (hs : 0 < s)
    {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (g : {j : Fin n // j ≠ i} → ℝ) :
    let m := ∫ y : ℝ, |y|^α ∂gaussianReal 0 1
    gaussianAngularMinorProfile hα hs x i E η hη g -
      Real.Gamma (1-α/2) • angularMinorEmpirical (half_pos hα.1) (by linarith [hα.2]) hs x i E η hη =
      (Real.Gamma (1-α/2)/m) • angularWeightedAverage n
        (angularMinorProfileCoefficients hα hs x i E η hη) (fun j => (centeredGaussianPower α (g j) : ℂ)) := by
  intro m
  let Γ := Real.Gamma (1-α/2)
  let J := {j : Fin n // j ≠ i}
  let F (j : J) := angularMinorProfileCoefficients hα hs x i E η hη j
  let c := Γ/m
  have hm : 0 < m := (standardGaussian_absPower_integrable_and_pos hα).2
  let H := angularMinorEmpirical (half_pos hα.1) (by linarith [hα.2]) hs x i E η hη
  have hH : angularWeightedAverage n F (fun _ => (m : ℂ)) = m • H := by
    dsimp only [H]
    rw [angularMinorEmpirical_eq_sum_nonpivot]
    unfold angularWeightedAverage
    rw [← Finset.smul_sum]
    have hN : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
    let Y := ∑ j : J, F j
    change (n : ℂ)⁻¹ • ((m : ℂ) • Y) = m • ((n : ℝ)⁻¹ • Y)
    rw [hN,← Complex.ofReal_inv,
      ofReal_smul_angularProfilePair m Y, ofReal_smul_angularProfilePair ((n : ℝ)⁻¹) (m • Y), smul_comm]
  have hΓ : Γ • H = c • angularWeightedAverage n F (fun _ => (m : ℂ)) := by
    rw [hH,smul_smul]
    have hc : c*m = Γ := by dsimp only [c]; field_simp [hm.ne']
    rw [hc]
  rw [gaussianAngularMinorProfile_eq_weighted]
  change c • angularWeightedAverage n F (fun j => ((|g j|^α : ℝ) : ℂ)) - Γ • H = _
  rw [hΓ, ← smul_sub c (angularWeightedAverage n F (fun j => ((|g j|^α : ℝ) : ℂ)))
    (angularWeightedAverage n F (fun _ => (m : ℂ)))]
  congr 1
  unfold angularWeightedAverage
  have hSub := smul_sub ((n : ℂ)⁻¹)
    (∑ j : J, ((|g j|^α : ℝ) : ℂ) • F j) (∑ j : J, (m : ℂ) • F j)
  rw [← hSub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_smul ((|g j|^α : ℝ) : ℂ) (m : ℂ) (F j), ← Complex.ofReal_sub]
  rfl

private theorem stronglyMeasurable_centeredGaussianAngularMinor {α s : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : 0 < s) {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    StronglyMeasurable (fun gx : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n =>
      angularWeightedAverage n (angularMinorProfileCoefficients hα hs gx.2 i E η hη)
        (fun j => (centeredGaussianPower α (gx.1 j) : ℂ))) := by
  let J := {j : Fin n // j ≠ i}
  let β := α/2
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp only [β]; linarith [hα.2]
  have hProfile := (continuous_angularWeightedProfilePair hβ hβ₁ (r := 1-β+s) (by linarith) (by linarith)).stronglyMeasurable
  have hPad : Measurable (fun gx : (J → ℝ) × UpperEntries n => zeroSites gx.2 {i}) :=
    (measurable_zeroSites {i}).comp measurable_snd
  have hF (j : J) : StronglyMeasurable (fun gx : (J → ℝ) × UpperEntries n =>
      angularMinorProfileCoefficients hα hs gx.2 i E η hη j) :=
    hProfile.comp_measurable ((measurable_rotatedDiagonalResolvent j.val E η hη).comp hPad)
  have hW (j : J) : StronglyMeasurable (fun gx : (J → ℝ) × UpperEntries n =>
      (centeredGaussianPower α (gx.1 j) : ℂ)) := by
    apply Measurable.stronglyMeasurable
    unfold centeredGaussianPower
    have h := (measurable_pi_apply j).comp (measurable_fst : Measurable (Prod.fst : (J → ℝ) × UpperEntries n → _))
    fun_prop
  unfold angularWeightedAverage
  exact (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset J)
    (fun j _ => (hW j).smul (hF j))).const_smul ((n : ℂ)⁻¹)

/-- The polynomial prefactor of the angular concentration net is absorbed by
halving its log-squared exponent. -/
theorem gaussianAngularPrefactor_le {D C : ℝ} (hD : 0 < D) (hC : 2*D ≤ C)
    {n : ℕ} (hn : 0 < n) (hLD : D ≤ Real.log n) (hL₁ : 1 ≤ Real.log n) :
    D*(Real.sqrt n/Real.log n)*Real.exp (-(Real.log n)^2/D) ≤
      C*Real.exp (-(Real.log n)^2/C) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 < Real.log n := zero_lt_one.trans_le hL₁
  let L := Real.log n
  have hEq : Real.sqrt n = Real.exp (L/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn']; dsimp only [L]; ring_nf
  have hExp : L/2-L^2/D ≤ -L^2/(2*D) := by
    have h := mul_le_mul_of_nonneg_right (show D ≤ L from hLD) hL.le
    apply (le_of_mul_le_mul_right _ (mul_pos zero_lt_two hD))
    field_simp [hD.ne']
    nlinarith only [h]
  have hShift : Real.exp (-L^2/(2*D)) ≤ Real.exp (-L^2/C) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg L)
      (mul_pos zero_lt_two hD) hC)
  calc
    _ ≤ D*Real.sqrt n*Real.exp (-L^2/D) := by
      have hd := div_le_self (Real.sqrt_nonneg (n : ℝ)) (show 1 ≤ L from hL₁)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hD.le) (Real.exp_nonneg _)
    _ = D*Real.exp (L/2-L^2/D) := by
      rw [hEq, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ D*Real.exp (-L^2/C) := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hExp).trans hShift) hD.le
    _ ≤ _ := mul_le_mul_of_nonneg_right ((show D ≤ 2*D by linarith).trans hC) (Real.exp_nonneg _)

/-- `znearz`: the concentration of Gaussian marks, averaged over any
independent upper array. The probability is expressed on the actual product. -/
theorem eventually_gaussianAngularMinorProfile_near_minor {α s : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : 0 < s) (hsβ : s < α/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (Q : Measure (UpperEntries n)), ∀ [IsProbabilityMeasure Q],
      ∀ (i : Fin n) (E η : ℝ) (hη : 0 < η),
      let P := Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)
      let Γ := Real.Gamma (1-α/2)
      (P.prod Q).real {gx |
        C*(Real.log n/Real.sqrt n)^s*η^(-α/2) <
          ‖gaussianAngularMinorProfile hα hs gx.2 i E η hη gx.1 -
           Γ • angularMinorEmpirical (half_pos hα.1) (by linarith [hα.2]) hs gx.2 i E η hη‖} ≤
        C*Real.exp (-(Real.log n)^2/C) := by
  obtain ⟨D,hD,hFrozen⟩ := exists_frozenGaussianAngularConcentration hα hs hsβ
  let m := ∫ y : ℝ, |y|^α ∂gaussianReal 0 1
  let c := Real.Gamma (1-α/2)/m
  have hm : 0 < m := (standardGaussian_absPower_integrable_and_pos hα).2
  have hc : 0 < c := div_pos (Real.Gamma_pos_of_pos (by linarith [hα.2])) hm
  let C := max (c*D) (2*D)
  have hC : 0 < C := (mul_pos zero_lt_two hD).trans_le (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop D,hLog.eventually_ge_atTop 1,eventually_ge_atTop (2 : ℕ)]
    with n hLD hL₁ hn
  intro Q hQ i E η hη P Γ
  let J := {j : Fin n // j ≠ i}
  let W := (Real.log n/Real.sqrt n)^s*η^(-α/2)
  let F (x : UpperEntries n) := angularMinorProfileCoefficients hα hs x i E η hη
  let S : Set ((J → ℝ) × UpperEntries n) := {gx | D*W <
    ‖angularWeightedAverage n (F gx.2) (fun j => (centeredGaussianPower α (gx.1 j) : ℂ))‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (stronglyMeasurable_centeredGaussianAngularMinor hα hs i E η hη).norm.measurable
  have hL : 0 < Real.log n := zero_lt_one.trans_le hL₁
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hDim : Fintype.card J ≤ n := (Fintype.card_le_of_injective
    (f := (Subtype.val : J → Fin n)) Subtype.val_injective).trans_eq (Fintype.card_fin n)
  have hEach (x : UpperEntries n) : P.real ((fun g => (g,x)) ⁻¹' S) ≤
      D*(Real.sqrt n/Real.log n)*Real.exp (-(Real.log n)^2/D) := by
    let A (j : J) := rotatedDiagonalResolvent (zeroSites x {i}) j E η hη
    have hA (j : J) : ‖(A j : ℂ)‖ ≤ η⁻¹ := by
      rw [norm_rotatedDiagonalResolvent]
      simpa only [one_div] using norm_diagonalResolvent_le_inv (zeroSites x {i}) j E η hη
    have hFroz := hFrozen (ι := J) hn hDim hη A hA
    change P.real {g | D*W < ‖angularWeightedAverage n (F x)
      (fun j => (centeredGaussianPower α (g j) : ℂ))‖} ≤ _
    have hFEq : F x = fun j : J => angularWeightedProfilePair (p := α/2) (r := 1-α/2+s)
        (half_pos hα.1) (by linarith [hα.2]) (by linarith [hα.2]) (by linarith) (A j) := rfl
    rw [hFEq]
    simpa only [P,W,neg_div,mul_assoc] using hFroz
  have hf : 0 ≤ D*(Real.sqrt n/Real.log n)*Real.exp (-(Real.log n)^2/D) := by positivity
  have hTail := measureReal_prod_le_of_good_sections P Q hS (G := univ) MeasurableSet.univ hf
    (fun x _ => hEach x)
  rw [compl_univ,measureReal_empty,add_zero] at hTail
  have hBig := gaussianAngularPrefactor_le hD (le_max_right (c*D) (2*D))
    (zero_lt_two.trans_le hn) (show D ≤ Real.log n from hLD) (show 1 ≤ Real.log n from hL₁)
  refine (measureReal_mono ?_).trans (hTail.trans hBig)
  intro gx hg
  change C*(Real.log n/Real.sqrt n)^s*η^(-α/2) <
    ‖gaussianAngularMinorProfile hα hs gx.2 i E η hη gx.1-
      Γ • angularMinorEmpirical (half_pos hα.1) (by linarith [hα.2]) hs gx.2 i E η hη‖ at hg
  rw [gaussianAngularMinorProfile_sub_mean,norm_smul,Real.norm_eq_abs,abs_of_pos hc] at hg
  change D*W < ‖angularWeightedAverage n (F gx.2) (fun j => (centeredGaussianPower α (gx.1 j) : ℂ))‖
  apply lt_of_mul_lt_mul_left _ hc.le
  exact (show c*(D*W) ≤ C*(Real.log n/Real.sqrt n)^s*η^(-α/2) by
    calc _ = (c*D)*W := by ring
         _ ≤ C*W := mul_le_mul_of_nonneg_right (le_max_left _ _) hW
         _ = _ := by dsimp only [W]; ring).trans_lt hg

end LevyProbe
