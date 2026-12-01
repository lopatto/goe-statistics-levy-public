module

public import EntryLaw.SmallAlphaGoodMinor

/-! The lower tails from Section 8 for the true one-deletion cavity forms. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Matrix Filter
open scoped MatrixOrder Topology

namespace LevyProbe

/-- `sestimate`, `siestimate4`, `stestimate`: conditional covariance estimates
integrated against the actual coupled removal minor. -/
theorem eventually_coupled_smallAlpha_cavity_tails {α ϖ ε a : ℝ}
    (hα : α ∈ Ioo 0 2) (ha : a ∈ Ioc 2 4) (hϖ : ϖ < 1/2)
    (hϖa : ϖ*(a/2) < 1/2) (hε : 0 < ε) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 1 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N) (E η : ℝ), 0 < η → (N : ℝ)^(-ϖ) ≤ η →
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂(removedLawAtCutoff p law N)) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂(removedLawAtCutoff p law N)) ≤ ε⁻¹ →
      let s := 1/(C*(Real.log N)^C)
      let P := coupledUpperPairs law N
      P.real {x | (diagonalCavitySum (removedFromPairs p x) i E η).im < s} < C*Real.exp (-(Real.log N)^2/C) ∧
      P.real {x | (stableDiagonalCavitySum p x i E η).im < s} < C*Real.exp (-(Real.log N)^2/C) ∧
      P.real {x | (diagonalCavitySum (removedFromPairs p x) i E η -
        singleSiteCavityError (removedFromPairs p x) i E η).im < s} < C*Real.exp (-(Real.log N)^2/C) := by
  let β := α/2
  let r := a/2
  let e₀ := ε/2
  let e₁ := ε^(1/β)/2
  let K := (ε⁻¹)^(1/2 : ℝ)+1
  let B := (ε⁻¹)^(r/2)+1
  let g := 8*((a-α)/(a-2))/((a-α)/(2-α))
  have hβ : β ∈ Ioc 0 1 := ⟨by dsimp only [β]; linarith [hα.1], by dsimp only [β]; linarith [hα.2]⟩
  have hr : r ∈ Ioc 0 2 := ⟨by dsimp only [r]; linarith [ha.1], by dsimp only [r]; linarith [ha.2]⟩
  have hϖβ : ϖ*β < 1/2 :=
    (mul_lt_mul_of_pos_right hϖ hβ.1).trans_le (by linarith [hβ.2])
  have he₀ : 0 < e₀ := by dsimp only [e₀]; positivity
  have he₁ : 0 < e₁ := by dsimp only [e₁]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨C₁,hC₁,hDiag⟩ := eventually_diagonal_smallAlpha_quadratic_tail hα hϖβ he₀ hK p law
  obtain ⟨C₂,hC₂,hFull⟩ := eventually_correlated_smallAlpha_quadratic_tail hα ha hϖ he₁ hB hK p law
  let C := max (C₁+C₂+7) (max 8 (max (2*Real.log 2)⁻¹ (max (4/α) (2*((g+2)/α)))))
  have hC₀ : C₁+C₂+7 ≤ C := le_max_left _ _
  have hC8 : 8 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCinv : (2*Real.log 2)⁻¹ ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCdiag : 4/α ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCfull : 2*((g+2)/α) ≤ C := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hC : 1 < C := (by norm_num : (1 : ℝ) < 8).trans_le hC8
  refine ⟨C,hC,?_⟩
  filter_upwards [hDiag,hFull,eventually_measureReal_removed_cavityMinor_bad_le hβ hr hϖ hϖβ hϖa hε p law,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with N hDiag hFull hBad hLog hN
  intro i j E η hη hHeight hMean hM s P
  let f := removalEntryValue p N
  let fₛ := stableEntryValue α N
  let L := Real.log N
  let s₁ := 2*Real.log 2*L^(-4/α)
  let s₂ := 2*Real.log 2*L^(-2*((g+2)/α))
  let g₀ := smallAlphaMinorGood (n := N) β r ε
  have hLog' : 1 ≤ L := hLog
  have hL : 0 < L := zero_lt_one.trans_le hLog'
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hGood : MeasurableSet {m : {a : UpperIndex N // ¬IncidentTo i a} → ℝ × ℝ |
      g₀ (coupledFrozenCovariance p i E η m)} :=
    (measurable_coupledFrozenCovariance p i E η hη) (measurableSet_smallAlphaMinorGood β r ε)
  have hBadM : MeasurableSet {x : UpperEntries N | ¬g₀ (cavityCovariance x i E η)} :=
    ((measurable_cavityCovariance i E η hη) (measurableSet_smallAlphaMinorGood β r ε)).compl
  have hBad' := hBad i j E η hη hHeight hMean hM
  have hCondDiag (m : {a : UpperIndex N // ¬IncidentTo i a} → ℝ × ℝ)
      (hm : g₀ (coupledFrozenCovariance p i E η m)) :
      let A := chosenCavityCovariance false (coupledFrozenCovariance p i E η m)
      (Measure.pi fun _ : Fin N => law.joint.map f).real {v | v ⬝ᵥ (A *ᵥ v) < s₁} ≤ C₁*Real.exp (-L^2/C₁) ∧
      (Measure.pi fun _ : Fin N => law.joint.map fₛ).real {v | v ⬝ᵥ (A *ᵥ v) < s₁} ≤ C₁*Real.exp (-L^2/C₁) := by
    let y := paddedCavityMinor i (fun a => removalEntryValue p N (m a))
    let A := coupledFrozenCovariance p i E η m
    have hA : A.PosSemidef := frozenCavityCovariance_posSemidef y i E η hη
    have hCap (k : Fin N) : A k k ≤ η⁻¹ := frozenCavityCovariance_diag_le y i E η hη k
    have h₁ : e₀*(N : ℝ) ≤ ∑ k, (A k k)^β := (le_div_iff₀ hN₀).mp hm.1
    have h₂ : (∑ k, A k k) ≤ K*(N : ℝ) := (div_le_iff₀ hN₀).mp hm.2.2.1
    rw [show law.joint.map f = (scaledEntryLaw law N).map (middlePart ((N : ℝ)^(-p.ν))) from
      map_removalEntryValue p law N]
    exact hDiag η hη hHeight N le_rfl A.diag (fun _ => hA.diag_nonneg) hCap h₁ h₂
  have hCondFull (m : {a : UpperIndex N // ¬IncidentTo i a} → ℝ × ℝ)
      (hm : g₀ (coupledFrozenCovariance p i E η m)) :
      let A := chosenCavityCovariance true (coupledFrozenCovariance p i E η m)
      (Measure.pi fun _ : Fin N => law.joint.map f).real {v | v ⬝ᵥ (A *ᵥ v) < s₂} ≤ C₂*Real.exp (-L^2/C₂) := by
    let y := paddedCavityMinor i (fun a => removalEntryValue p N (m a))
    let A := coupledFrozenCovariance p i E η m
    have hA : A.PosSemidef := frozenCavityCovariance_posSemidef y i E η hη
    have hWard : (∑ j, ∑ k, (A j k)^2) ≤ (N : ℝ)/η^2 := frozenCavityCovariance_sum_sq_le y i E η hη
    rw [show law.joint.map f = (scaledEntryLaw law N).map (middlePart ((N : ℝ)^(-p.ν))) from
      map_removalEntryValue p law N]
    exact hFull η hη hHeight N le_rfl (by linarith) hA ((le_div_iff₀ hN₀).mp hm.2.1)
      ((div_le_iff₀ hN₀).mp hm.2.2.1) hWard hm.2.2.2
  have hTailR := measureReal_coupled_cavity_tail_of_good p law i E η hη false
    (measurable_removalEntryValue p N) s₁ (mul_nonneg hC₁.le (Real.exp_nonneg _)) hGood hBadM hBad'
    (fun m hm => (hCondDiag m hm).1)
  have hTailS := measureReal_coupled_cavity_tail_of_good p law i E η hη false
    (measurable_stableEntryValue α N) s₁ (mul_nonneg hC₁.le (Real.exp_nonneg _)) hGood hBadM hBad'
    (fun m hm => (hCondDiag m hm).2)
  have hTailF := measureReal_coupled_cavity_tail_of_good p law i E η hη true
    (measurable_removalEntryValue p N) s₂ (mul_nonneg hC₂.le (Real.exp_nonneg _)) hGood hBadM hBad'
    hCondFull
  simp_rw [dotProduct_diagonal_cavityCovariance_eq _ i E η hη] at hTailR hTailS
  change P.real {x |
    (fun j => symmetricFill (removedFromPairs p x) i j) ⬝ᵥ
      (chosenCavityCovariance true (cavityCovariance (removedFromPairs p x) i E η) *ᵥ
        (fun j => symmetricFill (removedFromPairs p x) i j)) < s₂} ≤ _ at hTailF
  simp_rw [dotProduct_retained_full_cavityCovariance_eq _ i E η hη] at hTailF
  change P.real {x | (diagonalCavitySum (removedFromPairs p x) i E η).im < s₁} ≤ _ at hTailR
  change P.real {x | (stableDiagonalCavitySum p x i E η).im < s₁} ≤ _ at hTailS
  change P.real {x | (diagonalCavitySum (removedFromPairs p x) i E η -
    singleSiteCavityError (removedFromPairs p x) i E η).im < s₂} ≤ _ at hTailF
  have hTwo : 0 < 2*Real.log 2 := by positivity
  have hCpos : 0 < C := zero_lt_one.trans hC
  have hCoeff : C⁻¹ ≤ 2*Real.log 2 := by
    simpa only [inv_inv] using (inv_le_inv₀ hCpos (inv_pos.mpr hTwo)).mpr hCinv
  have hS {k : ℝ} (hk : k ≤ C) : s ≤ 2*Real.log 2*L^(-k) := by
    change 1/(C*L^C) ≤ _
    rw [one_div, mul_inv, ← Real.rpow_neg hL.le]
    exact mul_le_mul hCoeff (Real.rpow_le_rpow_of_exponent_le hLog' (neg_le_neg hk))
      (Real.rpow_nonneg hL.le _) hTwo.le
  have hExp {k : ℝ} (hk : 0 < k) (hkC : k ≤ C) : Real.exp (-L^2/k) ≤ Real.exp (-L^2/C) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg L) hk hkC)
  have hCombine {k : ℝ} (hk : 0 < k) (hK' : k+6 < C) :
      k*Real.exp (-L^2/k)+6*Real.exp (-L^2/8) < C*Real.exp (-L^2/C) := by
    calc
      _ ≤ k*Real.exp (-L^2/C)+6*Real.exp (-L^2/C) := add_le_add
        (mul_le_mul_of_nonneg_left (hExp hk (by linarith)) hk.le)
        (mul_le_mul_of_nonneg_left (hExp (by norm_num) hC8) (by norm_num))
      _ = (k+6)*Real.exp (-L^2/C) := by ring
      _ < _ := mul_lt_mul_of_pos_right hK' (Real.exp_pos _)
  have hMove {q : (UpperIndex N → ℝ × ℝ) → ℝ} {u k : ℝ} (hU : s ≤ u)
      (hk : 0 < k) (hkC : k+6 < C)
      (hP : P.real {x | q x < u} ≤ k*Real.exp (-L^2/k)+6*Real.exp (-L^2/8)) :
      P.real {x | q x < s} < C*Real.exp (-L^2/C) := by
    exact ((measureReal_mono (fun x hx => (show q x < s from hx).trans_le hU)).trans hP).trans_lt
      (hCombine hk hkC)
  have hS1 : s ≤ s₁ := by simpa only [s₁,neg_div] using hS hCdiag
  have hS2 : s ≤ s₂ := by simpa only [s₂,neg_mul] using hS hCfull
  exact ⟨hMove hS1 hC₁ (by linarith) hTailR,
    hMove hS1 hC₁ (by linarith) hTailS,
    hMove hS2 hC₂ (by linarith) hTailF⟩


/-- Schur's identity converts a positive lower bound on the imaginary
quadratic form into a reciprocal diagonal bound. -/
theorem norm_diagonalResolvent_le_inv_of_cavity_lower {n : ℕ} (x : UpperEntries n)
    (i : Fin n) (E η : ℝ) (hη : 0 < η) {s : ℝ} (hs : 0 < s)
    (hQ : s ≤ (diagonalCavitySum x i E η - singleSiteCavityError x i E η).im) :
    ‖diagonalResolvent x i E η‖ ≤ s⁻¹ := by
  let T := singleSiteCavityError x i E η
  let S := diagonalCavitySum x i E η
  let d := T - ((E : ℂ) + (η : ℂ)*Complex.I) - S
  have hIm : -d.im = η+(S-T).im := by
    dsimp only [d]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
    ring
  have hLower : s ≤ ‖d‖ := by
    calc
      _ ≤ η+(S-T).im := hQ.trans (le_add_of_nonneg_left hη.le)
      _ = -d.im := hIm.symm
      _ ≤ |d.im| := neg_le_abs _
      _ ≤ _ := Complex.abs_im_le_norm _
  rw [diagonalResolvent_eq_cavity_reciprocal x i E η hη.ne', norm_inv]
  exact (inv_le_inv₀ (hs.trans_le hLower) hs).mpr hLower

/-- Section 8 lower tails and maximum diagonal bound at the stated height
`N^(ε-s/α)`, for the retained matrix and its true coupled stable row. -/
theorem eventually_smallAlpha_cavity_tails_and_max_at_uniform_height {α ε : ℝ}
    (hα : α ∈ Ioo 0 2) (hε : ε ∈ Ioc 0 1)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 1 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (j : Fin N) (E η : ℝ), 0 < η →
      (N : ℝ)^(ε-1/2) ≤ η →
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂(removedLawAtCutoff p law N)) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂(removedLawAtCutoff p law N)) ≤ ε⁻¹ →
      let D := C*(Real.log N)^C
      let P := coupledUpperPairs law N
      (∀ i : Fin N,
        P.real {x | (diagonalCavitySum (removedFromPairs p x) i E η).im < D⁻¹} < C*Real.exp (-(Real.log N)^2/C) ∧
        P.real {x | (stableDiagonalCavitySum p x i E η).im < D⁻¹} < C*Real.exp (-(Real.log N)^2/C) ∧
        P.real {x | (diagonalCavitySum (removedFromPairs p x) i E η -
          singleSiteCavityError (removedFromPairs p x) i E η).im < D⁻¹} < C*Real.exp (-(Real.log N)^2/C)) ∧
      (removedLawAtCutoff p law N).real {x | ∃ i : Fin N, D < ‖diagonalResolvent x i E η‖} <
        C*Real.exp (-(Real.log N)^2/(2*C)) := by
  let ϖ := 1/2-ε
  let a := 2+ε
  have hϖ : ϖ < 1/2 := by dsimp [ϖ]; linarith only [hε.1]
  have ha : a ∈ Ioc 2 4 := ⟨by dsimp [a]; linarith only [hε.1], by dsimp [a]; linarith only [hε.2]⟩
  have hϖa : ϖ*(a/2) < 1/2 := by
    dsimp [ϖ,a]
    nlinarith only [hε.1,sq_nonneg ε]
  obtain ⟨C,hC,hT⟩ := eventually_coupled_smallAlpha_cavity_tails hα ha hϖ hϖa hε.1 p law
  have hC₀ : 0 < C := zero_lt_one.trans hC
  refine ⟨C,hC,?_⟩
  filter_upwards [hT, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (2*C),
    eventually_ge_atTop (1 : ℕ)] with N hT hLog hN
  intro j E η hη hHeight hMean hSecond D P
  let L := Real.log N
  have hL₂ : 2*C < L := hLog
  have hL : 0 < L := (mul_pos zero_lt_two hC₀).trans hL₂
  have hD : 0 < D := mul_pos hC₀ (Real.rpow_pos_of_pos hL _)
  have hHeight' : (N : ℝ)^(-ϖ) ≤ η := by simpa only [ϖ,neg_sub] using hHeight
  have hT' (i : Fin N) := hT i j E η hη hHeight' hMean hSecond
  have hTail (i : Fin N) :
      P.real {x | (diagonalCavitySum (removedFromPairs p x) i E η).im < D⁻¹} < C*Real.exp (-L^2/C) ∧
      P.real {x | (stableDiagonalCavitySum p x i E η).im < D⁻¹} < C*Real.exp (-L^2/C) ∧
      P.real {x | (diagonalCavitySum (removedFromPairs p x) i E η -
        singleSiteCavityError (removedFromPairs p x) i E η).im < D⁻¹} < C*Real.exp (-L^2/C) := by
    simpa only [one_div] using hT' i
  refine ⟨hTail,?_⟩
  let Bad : Set (UpperEntries N) := {x | ∃ i : Fin N, D < ‖diagonalResolvent x i E η‖}
  let BadQ (i : Fin N) : Set (UpperIndex N → ℝ × ℝ) := {x |
    (diagonalCavitySum (removedFromPairs p x) i E η -
      singleSiteCavityError (removedFromPairs p x) i E η).im < D⁻¹}
  have hMeasBad : MeasurableSet Bad := by
    have hEq : Bad = ⋃ i : Fin N, {x : UpperEntries N | D < ‖diagonalResolvent x i E η‖} := by
      ext x
      simp [Bad]
    rw [hEq]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
      (continuous_resolventEntry i i E η hη.ne').norm.measurable
  have hSub : removedFromPairs p ⁻¹' Bad ⊆ ⋃ i, BadQ i := by
    intro x hx
    obtain ⟨i,hi⟩ : ∃ i : Fin N, D < ‖diagonalResolvent (removedFromPairs p x) i E η‖ := hx
    refine mem_iUnion.mpr ⟨i,?_⟩
    change (diagonalCavitySum (removedFromPairs p x) i E η -
      singleSiteCavityError (removedFromPairs p x) i E η).im < D⁻¹
    by_contra! hh
    have h := norm_diagonalResolvent_le_inv_of_cavity_lower (removedFromPairs p x) i E η hη (inv_pos.mpr hD) hh
    rw [inv_inv] at h
    exact hi.not_ge h
  have hB : P.real (⋃ i, BadQ i) ≤ (N : ℝ)*(C*Real.exp (-L^2/C)) := by
    calc
      _ ≤ ∑ i, P.real (BadQ i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin N, C*Real.exp (-L^2/C) := Finset.sum_le_sum fun i _ => (hTail i).2.2.le
      _ = _ := by simp [nsmul_eq_mul]
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hAbs : (N : ℝ)*(C*Real.exp (-L^2/C)) < C*Real.exp (-L^2/(2*C)) := by
    calc
      _ = C*Real.exp (L-L^2/C) := by
        rw [show L-L^2/C = L+(-L^2/C) by ring, Real.exp_add]
        dsimp only [L]
        rw [Real.exp_log hN₀]
        ring
      _ < _ := by
        apply mul_lt_mul_of_pos_left _ hC₀
        apply Real.exp_lt_exp.mpr
        have hMain : L < L^2/(2*C) := (lt_div_iff₀ (mul_pos zero_lt_two hC₀)).mpr
          (by nlinarith [mul_lt_mul_of_pos_right hL₂ hL])
        rw [show L^2/(2*C) = L^2/C/2 by ring] at hMain
        rw [show -L^2/(2*C) = -(L^2/C/2) by ring]
        linarith only [hMain]
  change (removedLawAtCutoff p law N).real Bad < _
  have hMap : P.map (removedFromPairs p) = removedLawAtCutoff p law N := map_coupledUpperPairs_removed p law N
  rw [← hMap, map_measureReal_apply (measurable_removedFromPairs p N) hMeasBad]
  exact ((measureReal_mono hSub).trans hB).trans_lt hAbs

/-- Cavity tails and the maximum bound at a fixed angular exponent. -/
theorem eventually_smallAlpha_cavity_tails_and_max {α s ε : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hε : ε ∈ Ioc 0 1)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 1 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (j : Fin N) (E η : ℝ), 0 < η →
      (N : ℝ)^(ε-s/α) ≤ η →
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂(removedLawAtCutoff p law N)) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂(removedLawAtCutoff p law N)) ≤ ε⁻¹ →
      let D := C*(Real.log N)^C
      let P := coupledUpperPairs law N
      (∀ i : Fin N,
        P.real {x | (diagonalCavitySum (removedFromPairs p x) i E η).im < D⁻¹} < C*Real.exp (-(Real.log N)^2/C) ∧
        P.real {x | (stableDiagonalCavitySum p x i E η).im < D⁻¹} < C*Real.exp (-(Real.log N)^2/C) ∧
        P.real {x | (diagonalCavitySum (removedFromPairs p x) i E η -
          singleSiteCavityError (removedFromPairs p x) i E η).im < D⁻¹} < C*Real.exp (-(Real.log N)^2/C)) ∧
      (removedLawAtCutoff p law N).real {x | ∃ i : Fin N, D < ‖diagonalResolvent x i E η‖} <
        C*Real.exp (-(Real.log N)^2/(2*C)) := by
  obtain ⟨C,hC,hTail⟩ := eventually_smallAlpha_cavity_tails_and_max_at_uniform_height hα hε p law
  refine ⟨C,hC,hTail.mono fun N h j E η hη hHeight => ?_⟩
  have hN : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt j.isLt)
  have hsα : s/α < 1/2 := (div_lt_iff₀ hα.1).mpr (by linarith only [hs.2])
  have hFloor : (N : ℝ)^(ε-1/2) ≤ η :=
    (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hsα])).trans hHeight
  exact h j E η hη hFloor

end LevyProbe
