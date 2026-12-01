module

public import Limiting.AngularProfileRegularity
public import Local.Exchangeability
public import Local.CavityProduct

/-! Angular empirical profiles and the single-deletion rank transfer for `zgamma`. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- Rotate a diagonal resolvent into the angular half-plane. -/
def rotatedDiagonalResolvent {n : ℕ} (x : UpperEntries n) (j : Fin n) (E η : ℝ)
    (hη : 0 < η) : AngularHalfPlane :=
  ⟨-Complex.I*diagonalResolvent x j E η, by
    simpa [Complex.mul_re] using (diagonalResolvent_im_pos x j E η hη).le⟩

theorem measurable_rotatedDiagonalResolvent {n : ℕ} (j : Fin n) (E η : ℝ) (hη : 0 < η) :
    Measurable (fun x : UpperEntries n => rotatedDiagonalResolvent x j E η hη) :=
  (((continuous_resolventEntry j j E η hη.ne').const_mul (-Complex.I)).measurable).subtype_mk

theorem norm_rotatedDiagonalResolvent {n : ℕ} (x : UpperEntries n) (j : Fin n) (E η : ℝ) (hη : 0 < η) :
    ‖(rotatedDiagonalResolvent x j E η hη : ℂ)‖ = ‖diagonalResolvent x j E η‖ := by
  simp only [rotatedDiagonalResolvent,norm_mul,norm_neg,Complex.norm_I,one_mul]

/-- The Hölder angular profile at regularity `1 - β + s`. -/
def cavityAngularPower {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s)
    (z : AngularHalfPlane) : AngularProfilePair :=
  angularWeightedProfilePair hβ hβ₁ (r := 1-β+s) (by linarith) (by linarith) z

private theorem norm_cavityAngularPower_diagonal_le {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s)
    {n : ℕ} (x : UpperEntries n) (j : Fin n) (E η : ℝ) (hη : 0 < η) :
    ‖cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη)‖ ≤ 2*η^(-β) := by
  have h := norm_angularWeightedProfilePair_le hβ hβ₁ (r := 1-β+s) (by linarith) (by linarith)
    (rotatedDiagonalResolvent x j E η hη)
  refine h.trans ?_
  have hD := norm_diagonalResolvent_le_inv x j E η hη
  rw [norm_rotatedDiagonalResolvent]
  calc
    _ ≤ 2*(η⁻¹)^β := mul_le_mul (max_le (by norm_num) (by linarith))
      (Real.rpow_le_rpow (norm_nonneg _) (by simpa only [one_div] using hD) hβ.le)
      (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num)
    _ = _ := by rw [← Real.rpow_neg_eq_inv_rpow]

theorem integrable_cavityAngularPower_diagonal {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s)
    {n : ℕ} (P : Measure (UpperEntries n)) [IsFiniteMeasure P] (j : Fin n) (E η : ℝ) (hη : 0 < η) :
    Integrable (fun x => cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη)) P := by
  have hSM := (continuous_angularWeightedProfilePair hβ hβ₁ (r := 1-β+s) (by linarith) (by linarith)).stronglyMeasurable
  refine (integrable_const (2*η^(-β))).mono'
    (hSM.comp_measurable (measurable_rotatedDiagonalResolvent j E η hη)).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => norm_cavityAngularPower_diagonal_le hβ hβ₁ hs x j E η hη

/-- The angular empirical profile on the full diagonal. -/
def angularDiagonalEmpirical {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s)
    {n : ℕ} (x : UpperEntries n) (E η : ℝ) (hη : 0 < η) : AngularProfilePair :=
  (n : ℝ)⁻¹ • ∑ j : Fin n, cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη)

/-- The active minor profile has the same normalization; remove the deterministic padded term. -/
def angularMinorEmpirical {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s)
    {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) (hη : 0 < η) : AngularProfilePair :=
  angularDiagonalEmpirical hβ hβ₁ hs (zeroSites x {i}) E η hη -
    (n : ℝ)⁻¹ • cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent (zeroSites x {i}) i E η hη)

/-- The pointwise rank transfer in the weighted norm has the stronger decay
`N⁻ˢ η⁻ᵝ`, before taking either expectation. -/
theorem norm_angularMinorEmpirical_sub_diagonalEmpirical_le {β s : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s) (hsβ : s < β)
    {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    ‖angularMinorEmpirical hβ hβ₁ hs x i E η hη-angularDiagonalEmpirical hβ hβ₁ hs x E η hη‖ ≤
      (18+32*β)*(n : ℝ)^(-s)*η^(-β) := by
  let x' := zeroSites x {i}
  let d (j : Fin n) := ‖diagonalResolvent x' j E η-diagonalResolvent x j E η‖
  let F (w : UpperEntries n) (j : Fin n) := cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent w j E η hη)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt i.isLt)
  have hK : 0 ≤ η^(-(β-s)) := Real.rpow_nonneg hη.le _
  have hs₁ : s ≤ 1 := (hsβ.trans hβ₁).le
  have hD (j : Fin n) : ‖F x' j-F x j‖ ≤ 4*(d j)^β+8*β*η^(-(β-s))*(d j)^s := by
    have h := norm_angularWeightedProfilePair_sub_le hβ hβ₁ hs hsβ
      (rotatedDiagonalResolvent x' j E η hη) (rotatedDiagonalResolvent x j E η hη)
    have hNorm : ‖(rotatedDiagonalResolvent x' j E η hη : ℂ)-(rotatedDiagonalResolvent x j E η hη : ℂ)‖ = d j := by
      change ‖-Complex.I*diagonalResolvent x' j E η-(-Complex.I)*diagonalResolvent x j E η‖ = _
      rw [← mul_sub,norm_mul,norm_neg,Complex.norm_I,one_mul]
    rw [hNorm,norm_rotatedDiagonalResolvent,norm_rotatedDiagonalResolvent] at h
    refine h.trans (add_le_add_right ?_ _)
    have hMax := max_le (norm_diagonalResolvent_le_inv x' j E η hη) (norm_diagonalResolvent_le_inv x j E η hη)
    have hPower := Real.rpow_le_rpow (show 0 ≤ max ‖diagonalResolvent x' j E η‖ ‖diagonalResolvent x j E η‖ from
      (norm_nonneg _).trans (le_max_left _ _)) hMax (sub_nonneg.mpr hsβ.le)
    rw [one_div,← Real.rpow_neg_eq_inv_rpow] at hPower
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower (by positivity)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hAvg (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
      (n : ℝ)⁻¹*(∑ j, (d j)^r) ≤ 4/((n : ℝ)*η)^r := by
    have h := average_rpow_diagonal_zeroSite_sub_le x i E η r hη hr hr₁
    simpa only [d,x',norm_sub_rev,div_eq_inv_mul] using h
  let B := angularDiagonalEmpirical hβ hβ₁ hs x' E η hη-angularDiagonalEmpirical hβ hβ₁ hs x E η hη
  have hEmp : ‖B‖ ≤ 16/((n : ℝ)*η)^β+32*β*η^(-(β-s))/((n : ℝ)*η)^s := by
    change ‖(n : ℝ)⁻¹ • (∑ j, F x' j) - (n : ℝ)⁻¹ • (∑ j, F x j)‖ ≤ _
    rw [← smul_sub ((n : ℝ)⁻¹) (∑ j, F x' j) (∑ j, F x j),
      ← Finset.sum_sub_distrib,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
    calc
      _ ≤ (n : ℝ)⁻¹* (∑ j, ‖F x' j-F x j‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
      _ ≤ (n : ℝ)⁻¹* (∑ j, (4*(d j)^β+8*β*η^(-(β-s))*(d j)^s)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hD j) (inv_nonneg.mpr hn.le)
      _ = 4*((n : ℝ)⁻¹*(∑ j, (d j)^β))+(8*β*η^(-(β-s)))*((n : ℝ)⁻¹*(∑ j, (d j)^s)) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        ring
      _ ≤ 4*(4/((n : ℝ)*η)^β)+(8*β*η^(-(β-s)))*(4/((n : ℝ)*η)^s) := add_le_add
        (mul_le_mul_of_nonneg_left (hAvg β hβ hβ₁.le) (by norm_num))
        (mul_le_mul_of_nonneg_left (hAvg s hs hs₁) (by positivity))
      _ = _ := by ring
  have hOmit : ‖(n : ℝ)⁻¹ • F x' i‖ ≤ 2*(n : ℝ)⁻¹*η^(-β) := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
    exact (mul_le_mul_of_nonneg_left (norm_cavityAngularPower_diagonal_le hβ hβ₁ hs x' i E η hη)
      (inv_nonneg.mpr hn.le)).trans_eq (by ring)
  have hSrc : ‖angularMinorEmpirical hβ hβ₁ hs x i E η hη-angularDiagonalEmpirical hβ hβ₁ hs x E η hη‖ ≤
      ‖B‖+‖(n : ℝ)⁻¹ • F x' i‖ := by
    change ‖(angularDiagonalEmpirical hβ hβ₁ hs x' E η hη-(n : ℝ)⁻¹ • F x' i) -
      angularDiagonalEmpirical hβ hβ₁ hs x E η hη‖ ≤ _
    rw [sub_right_comm]
    exact norm_sub_le _ _
  refine hSrc.trans ((add_le_add hEmp hOmit).trans ?_)
  have hFirst : 16/((n : ℝ)*η)^β = 16*(n : ℝ)^(-β)*η^(-β) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), Real.mul_rpow hn.le hη.le,mul_assoc]
  have hMiddle : 32*β*η^(-(β-s))/((n : ℝ)*η)^s = 32*β*(n : ℝ)^(-s)*η^(-β) := by
    rw [div_eq_mul_inv,← Real.rpow_neg (by positivity),Real.mul_rpow hn.le hη.le]
    calc
      _ = 32*β*(n : ℝ)^(-s)*(η^(-(β-s))*η^(-s)) := by ring
      _ = _ := by rw [← Real.rpow_add hη,show -(β-s)+ -s = -β by ring]
  have hNβ := Real.rpow_le_rpow_of_exponent_le hn₁ (show -β ≤ -s by linarith)
  have hN₀ : (n : ℝ)⁻¹ ≤ (n : ℝ)^(-s) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  rw [hFirst,hMiddle]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNβ (by norm_num : (0 : ℝ) ≤ 16))
    (Real.rpow_nonneg hη.le (-β))
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN₀ (by norm_num : (0 : ℝ) ≤ 2))
    (Real.rpow_nonneg hη.le (-β))
  linarith only [h₁,h₂]


/-- Active and padded averages differ only by the deterministic pivot profile. -/
theorem angularMinorEmpirical_eq_sum_nonpivot {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s)
    {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    angularMinorEmpirical hβ hβ₁ hs x i E η hη =
      (n : ℝ)⁻¹ • ∑ j : {j : Fin n // j ≠ i}, cavityAngularPower hβ hβ₁ hs
        (rotatedDiagonalResolvent (zeroSites x {i}) j E η hη) := by
  unfold angularMinorEmpirical angularDiagonalEmpirical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  let f (j : Fin n) := cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent (zeroSites x {i}) j E η hη)
  let A := ∑ j : {j : Fin n // j ≠ i}, f j
  change (n : ℝ)⁻¹ • (f i+A)-(n : ℝ)⁻¹ • f i = (n : ℝ)⁻¹ • A
  rw [smul_add ((n : ℝ)⁻¹) (f i) A, add_sub_cancel_left]

/-- The deleted diagonal's rotated value is deterministic. -/
theorem rotatedDiagonalResolvent_zeroSites_pivot_eq {n : ℕ} (x y : UpperEntries n)
    (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    rotatedDiagonalResolvent (zeroSites x {i}) i E η hη =
      rotatedDiagonalResolvent (zeroSites y {i}) i E η hη := by
  apply Subtype.ext
  change -Complex.I * resolventEntry (zeroSites x {i}) i i E η =
    -Complex.I * resolventEntry (zeroSites y {i}) i i E η
  rw [resolventEntry_zeroSites_of_mem _ {i} E η hη.ne' i (Finset.mem_singleton_self i),
    resolventEntry_zeroSites_of_mem _ {i} E η hη.ne' i (Finset.mem_singleton_self i)]

private theorem integrable_cavityAngularPower_diagonal_comp {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hs : 0 < s) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {n : ℕ} {f : Ω → UpperEntries n} (hf : Measurable f) (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    Integrable (fun x => cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent (f x) i E η hη)) P := by
  have hSM := (continuous_angularWeightedProfilePair hβ hβ₁ (r := 1-β+s) (by linarith) (by linarith)).stronglyMeasurable
  refine (integrable_const (2*η^(-β))).mono'
    (hSM.comp_measurable ((measurable_rotatedDiagonalResolvent i E η hη).comp hf)).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => norm_cavityAngularPower_diagonal_le hβ hβ₁ hs (f x) i E η hη

theorem integrable_angularDiagonalEmpirical {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s)
    {n : ℕ} (P : Measure (UpperEntries n)) [IsFiniteMeasure P] (E η : ℝ) (hη : 0 < η) :
    Integrable (fun x => angularDiagonalEmpirical hβ hβ₁ hs x E η hη) P :=
  (integrable_finsetSum (Finset.univ : Finset (Fin n))
    (fun j _ => integrable_cavityAngularPower_diagonal hβ hβ₁ hs P j E η hη)).smul ((n : ℝ)⁻¹)

theorem integrable_angularMinorEmpirical {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s)
    {n : ℕ} (P : Measure (UpperEntries n)) [IsFiniteMeasure P] (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    Integrable (fun x => angularMinorEmpirical hβ hβ₁ hs x i E η hη) P := by
  simp_rw [angularMinorEmpirical_eq_sum_nonpivot]
  exact (integrable_finsetSum (Finset.univ : Finset {j : Fin n // j ≠ i})
    (fun j _ => integrable_cavityAngularPower_diagonal_comp hβ hβ₁ hs P
      (measurable_zeroSites {i}) (j : Fin n) E η hη)).smul ((n : ℝ)⁻¹)

/-- Exchangeability identifies the full empirical Bochner mean with one site. -/
theorem integral_angularDiagonalEmpirical_eq_entry {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s)
    {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    let P := Measure.pi (fun _ : UpperIndex n => μ)
    (∫ x, angularDiagonalEmpirical hβ hβ₁ hs x E η hη ∂P) =
      ∫ x, cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x i E η hη) ∂P := by
  let P := Measure.pi (fun _ : UpperIndex n => μ)
  let F (j : Fin n) (x : UpperEntries n) := cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη)
  let A := ∫ x, F i x ∂P
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hI (j : Fin n) : Integrable (F j) P := integrable_cavityAngularPower_diagonal hβ hβ₁ hs P j E η hη
  have hEq (j : Fin n) : (∫ x, F j x ∂P) = A := by
    let σ := Equiv.swap j i
    have hσ := measurePreserving_permuteUpper σ μ
    have hSM : AEStronglyMeasurable (F j) (P.map (permuteUpper σ)) := by rw [hσ.map_eq]; exact (hI j).aestronglyMeasurable
    have hMap : (∫ x, F j (permuteUpper σ x) ∂P) = ∫ x, F j x ∂P := by
      rw [← integral_map hσ.measurable.aemeasurable hSM, hσ.map_eq]
    rw [← hMap]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      apply congrArg (cavityAngularPower hβ hβ₁ hs)
      apply Subtype.ext
      have hσj : σ j = i := Equiv.swap_apply_left j i
      simp only [rotatedDiagonalResolvent,diagonalResolvent,resolventEntry_permuteUpper σ _ _ _ E η hη.ne',hσj]
  change (∫ x, (n : ℝ)⁻¹ • ∑ j, F j x ∂P) = A
  rw [integral_smul ((n : ℝ)⁻¹) (fun x : UpperEntries n => ∑ j, F j x),
    integral_finsetSum _ (fun j _ => hI j)]
  simp_rw [hEq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hn.ne', one_smul]

/-- Bochner means of the minor and the full diagonal differ by the same
rank-error scale, compared directly to the one-site mean. -/
theorem norm_integral_angularMinorEmpirical_sub_entry_le {β s : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s) (hsβ : s < β) {n : ℕ}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (i j : Fin n) (E η : ℝ) (hη : 0 < η) :
    let P := Measure.pi (fun _ : UpperIndex n => μ)
    ‖(∫ x, angularMinorEmpirical hβ hβ₁ hs x i E η hη ∂P)-
      (∫ x, cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη) ∂P)‖ ≤
      (18+32*β)*(n : ℝ)^(-s)*η^(-β) := by
  let P := Measure.pi (fun _ : UpperIndex n => μ)
  let F (x : UpperEntries n) := angularMinorEmpirical hβ hβ₁ hs x i E η hη
  let A (x : UpperEntries n) := angularDiagonalEmpirical hβ hβ₁ hs x E η hη
  let R := (18+32*β)*(n : ℝ)^(-s)*η^(-β)
  have hFI : Integrable F P := integrable_angularMinorEmpirical hβ hβ₁ hs P i E η hη
  have hAI : Integrable A P := integrable_angularDiagonalEmpirical hβ hβ₁ hs P E η hη
  change ‖(∫ x, F x ∂P)-(∫ x, _ ∂P)‖ ≤ R
  rw [← integral_angularDiagonalEmpirical_eq_entry hβ hβ₁ hs μ j E η hη]
  change ‖(∫ x, F x ∂P)-(∫ x, A x ∂P)‖ ≤ R
  rw [← integral_sub hFI hAI]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _x : UpperEntries n, R ∂P :=
      integral_mono (hFI.sub hAI).norm (integrable_const _) fun x =>
        norm_angularMinorEmpirical_sub_diagonalEmpirical_le hβ hβ₁ hs hsβ x i E η hη
    _ = _ := by simp

end LevyProbe
