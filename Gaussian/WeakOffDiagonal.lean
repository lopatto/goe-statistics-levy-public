module

public import Gaussian.DeformedRowConcentration
public import Gaussian.WeakDiagonalPoint

/-! Off-diagonal entry control using the same one-site minors as the Schur trace. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The first-order Schur term is the exact Gaussian row linear form. -/
theorem norm_resolventEntry_eq_diag_mul_minorRowLinear {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (j : {a : Fin n // a ≠ i}) (E η : ℝ) (hη : η ≠ 0) :
    ‖resolventEntry y i j E η‖ =
      ‖diagonalResolvent y i E η‖*
        ‖realRowLinearForm (fun k => minorResolvent y i E η j k) (fun k => symmetricFill y i k)‖ := by
  rw [resolventEntry_symmetric y i j E η,resolventEntry_column_eq_minor_mulVec y i j E η hη,
    norm_mul,norm_neg]
  congr 1
  apply congrArg norm
  simp only [Matrix.mulVec,dotProduct,realRowLinearForm]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ * (symmetricFill y k i : ℂ) = _ * (symmetricFill y i k : ℂ)
  rw [show symmetricFill y k i = symmetricFill y i k by simp [symmetricFill,min_comm,max_comm]]

private theorem norm_inversePole_le_inv_im {J : Type*} [Fintype J] (d : J → ℝ)
    {w : ℂ} (hw : 0 < w.im) (i : J) :
    ‖inversePole d w i‖ ≤ w.im⁻¹ := by
  unfold inversePole
  rw [norm_inv]
  apply inv_anti₀ hw
  have h := Complex.abs_im_le_norm ((d i : ℂ)-w)
  rwa [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hw] at h

/-- Absorb the one-deletion error using the diagonal approximation. This gives
a weight proportional to the product of the two physical imaginary diagonals. -/
theorem sq_norm_resolventEntry_le_im_inversePole_mul_im_inversePole {n : ℕ}
    (u y : UpperEntries n) (i : Fin n) (j : {a : Fin n // a ≠ i})
    {s E η c L : ℝ} (hs : 0 < s) (hη : 0 < η) (hc : 0 < c) (hL : 0 ≤ L)
    (w : ℂ) (hw : 0 < w.im) (hsv : c*s ≤ w.im) :
    let d := fun i => symmetricFill u i i
    let g := inversePole d w
    let τ := 16*L^2*s/((n : ℝ)*η)
    (∀ k, ‖diagonalResolvent y k E η-g k‖ ≤ (g k).im) →
    2*τ/w.im ≤ 1/2 →
    ‖realRowLinearForm (fun k => minorResolvent y i E η j k) (fun k => symmetricFill y i k)‖ ≤
      (4*L)*Real.sqrt (s/(n : ℝ)*(minorResolvent y i E η j j).im/η) →
    ‖resolventEntry y i j E η‖^2 ≤ (256*L^2/c/((n : ℝ)*η))*(g i).im*(g j).im := by
  intro d g τ hDiag hAbsorb hLin
  let Q := realRowLinearForm (fun k => minorResolvent y i E η j k) (fun k => symmetricFill y i k)
  let a := ‖diagonalResolvent y i E η‖
  let B := ‖resolventEntry y i j E η‖^2
  let M := (minorResolvent y i E η j j).im
  let R := (diagonalResolvent y j E η).im
  let N := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have ha : 0 < a := (diagonalResolvent_im_pos y i E η hη).trans_le (Complex.im_le_norm _)
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hM : 0 ≤ M := by
    have h := minorResolvent_ward y i j E η hη.ne'
    change (∑ k, ‖minorResolvent y i E η j k‖^2) = M/η at h
    have h' := (Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg
      ‖minorResolvent y i E η j k‖))
    rw [h] at h'
    simpa only [zero_mul] using (le_div_iff₀ hη).mp h'
  have hg (k : Fin n) : 0 ≤ (g k).im := by
    change 0 ≤ (inversePole d w k).im
    rw [inversePole_im_eq_height_mul_normSq]
    exact mul_nonneg hw.le (Complex.normSq_nonneg _)
  have haUpper : a ≤ 2*‖g i‖ := by
    have h := (hDiag i).trans (Complex.im_le_norm (g i))
    calc
      _ = ‖(diagonalResolvent y i E η-g i)+g i‖ := by unfold a; rw [sub_add_cancel]
      _ ≤ ‖diagonalResolvent y i E η-g i‖+‖g i‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [h]
  have hR : R ≤ 2*(g j).im := by
    have h := (Complex.im_le_norm (diagonalResolvent y j E η-g j)).trans (hDiag j)
    rw [Complex.sub_im] at h
    unfold R
    linarith only [h]
  have hR₀ : 0 ≤ R := (diagonalResolvent_im_pos y j E η hη).le
  have hLin' : ‖Q‖^2 ≤ τ*M := by
    have hT₀ : 0 ≤ (4*L)*Real.sqrt (s/N*M/η) := by positivity
    have hT := (sq_le_sq₀ (norm_nonneg Q) hT₀).2 hLin
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hT
    exact hT.trans_eq (by unfold τ N; ring)
  have hB₁ : B ≤ a^2*τ*M := by
    unfold B
    rw [norm_resolventEntry_eq_diag_mul_minorRowLinear y i j E η hη.ne']
    change (a*‖Q‖)^2 ≤ _
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hLin' (sq_nonneg _)
  have hM₁ : M ≤ R+B/a := by
    unfold M R
    rw [minorResolvent_apply_eq_sub y i j j E η hη,Complex.sub_im,
      ← diagonalResolvent,resolventEntry_symmetric y j i E η]
    let P := resolventEntry y i j E η*(diagonalResolvent y i E η)⁻¹*resolventEntry y i j E η
    change (diagonalResolvent y j E η).im-P.im ≤ _
    have h := (neg_le_abs P.im).trans (Complex.abs_im_le_norm P)
    have hP : ‖P‖ = B/a := by unfold P B a; rw [norm_mul,norm_mul,norm_inv]; ring
    rw [hP] at h
    linarith only [h]
  have hCoef : a*τ ≤ 1/2 := by
    have hG := norm_inversePole_le_inv_im d hw i
    have h := haUpper.trans (mul_le_mul_of_nonneg_left hG (by norm_num))
    calc
      _ ≤ (2*w.im⁻¹)*τ := mul_le_mul_of_nonneg_right h hτ
      _ = 2*τ/w.im := by ring
      _ ≤ _ := hAbsorb
  have hAbs : B ≤ 2*a^2*τ*R := by
    have h' := hB₁.trans (mul_le_mul_of_nonneg_left hM₁
      (mul_nonneg (sq_nonneg a) hτ))
    have h'' : a^2*τ*(R+B/a) = a^2*τ*R+(a*τ)*B := by
      field_simp [ha.ne']
    rw [h''] at h'
    have hBt := mul_le_mul_of_nonneg_right hCoef hB
    linarith only [h',hBt]
  have hsv' : s/w.im ≤ 1/c := by
    rw [div_le_div_iff₀ hw hc]
    simpa only [mul_comm,mul_one,one_mul] using hsv
  have hGsq : a^2 ≤ 4*Complex.normSq (g i) := by
    have h := pow_le_pow_left₀ ha.le haUpper 2
    rwa [mul_pow,Complex.sq_norm (g i),show (2 : ℝ)^2=4 by norm_num] at h
  calc
    B ≤ 2*a^2*τ*R := hAbs
    _ ≤ 2*(4*Complex.normSq (g i))*τ*(2*(g j).im) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGsq (by norm_num)) hτ)
        hR hR₀ (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))) hτ)
    _ = (256*L^2/(N*η))*(s/w.im)*(g i).im*(g j).im := by
      have hGi : (g i).im = w.im*Complex.normSq (g i) := inversePole_im_eq_height_mul_normSq d w i
      rw [hGi]
      unfold τ N
      field_simp [hw.ne',hN.ne',hη.ne']
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hsv' (show 0 ≤ 256*L^2/(N*η) by positivity)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (hg i)) (hg j)).trans_eq (by ring)

/-- Every linear row form lies below its exact conditional threshold. -/
def gaussianLinearWardGood {n : ℕ} (s E η L : ℝ) : Set (UpperEntries n) :=
  {y | ∀ (i : Fin n) (j : {a : Fin n // a ≠ i}),
    ‖realRowLinearForm (fun k => minorResolvent y i E η j k) (fun k => symmetricFill y i k)‖ ≤
      (4*L)*Real.sqrt (s/(n : ℝ)*(minorResolvent y i E η j j).im/η)}

/-- The finite family of conditional linear tests is jointly measurable. -/
theorem measurableSet_gaussianLinearWardGood {n : ℕ} {s E η L : ℝ} (hη : η ≠ 0) :
    MeasurableSet (gaussianLinearWardGood (n := n) s E η L) := by
  unfold gaussianLinearWardGood
  simp_rw [← Set.iInter_ofPred]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  let a (y : UpperEntries n) (k : {a : Fin n // a ≠ i}) := minorResolvent y i E η j k
  have ha (k : {a : Fin n // a ≠ i}) : Measurable (fun y => a y k) := by
    simp_rw [a,minorResolvent_apply_eq_padded _ i j k E η hη]
    exact (continuous_resolventEntry j.val k.val E η hη).measurable.comp (measurable_zeroSites {i})
  have hTest : Measurable (fun y : UpperEntries n =>
      realRowLinearForm (a y) (fun k => symmetricFill y i k)) := by
    unfold realRowLinearForm
    exact Finset.measurable_fun_sum _ fun k _ =>
      (ha k).mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (rowUpperIndex i k.val)))
  have hm : Measurable (fun y : UpperEntries n => (a y j).im) :=
    Complex.continuous_im.measurable.comp (ha j)
  have hBound : Measurable (fun y : UpperEntries n =>
      (4*L)*Real.sqrt (s/(n : ℝ)*(a y j).im/η)) :=
    (Real.continuous_sqrt.measurable.comp ((hm.const_mul (s/(n : ℝ))).div_const η)).const_mul (4*L)
  exact measurableSet_le hTest.norm hBound

/-- One finite union suffices for all conditional linear Gaussian row errors. -/
theorem measureReal_gaussianLinearWardGood_compl_le {n : ℕ}
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s η L : ℝ} (hs : 0 < s) (E : ℝ) (hη : 0 < η) (hL : 0 ≤ L) :
    (gaussianFrom u s).real (gaussianLinearWardGood s E η L)ᶜ ≤
      (n : ℝ)^2*4*Real.exp (-L^2) := by
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := by
    unfold μ
    rw [← map_gaussianFromStandardUpper]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_gaussianFromStandardUpper u s).aemeasurable).2 inferInstance
  let S (i : Fin n) (j : {a : Fin n // a ≠ i}) := {y : UpperEntries n |
    (4*L)*Real.sqrt (s/(n : ℝ)*(minorResolvent y i E η j j).im/η) <
      ‖realRowLinearForm (fun k => minorResolvent y i E η j k) (fun k => symmetricFill y i k)‖}
  have hEq : (gaussianLinearWardGood (n := n) s E η L)ᶜ = ⋃ i, ⋃ j, S i j := by
    ext y
    simp [gaussianLinearWardGood,S,not_le]
  change μ.real (gaussianLinearWardGood s E η L)ᶜ ≤ _
  rw [hEq]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, μ.real (S i j) :=
      Finset.sum_le_sum fun _ _ => measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, (n : ℝ)*(4*Real.exp (-L^2)) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _j : {a : Fin n // a ≠ i}, 4*Real.exp (-L^2) :=
          Finset.sum_le_sum fun j _ =>
            measureReal_gaussianFrom_minorRow_linear_ward_le u hDiag i j hs E η hη L hL
        _ ≤ _ := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Fintype.card_subtype_le (fun a : Fin n => a ≠ i)).trans_eq (Fintype.card_fin n)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]; ring

end LevyProbe
