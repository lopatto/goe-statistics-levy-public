module

public import Gaussian.DeformedShiftVarianceContourLocalizedHorizontal
public import Gaussian.DeformedShiftVarianceContourCompactHorizontal
public import Gaussian.DeformedShiftVarianceContourNativeSameIntegral
public import Gaussian.DeformedShiftVarianceContourNativeMixedIntegral
public import Gaussian.DeformedShiftVarianceContourQuadrants

/-! Each full compact-test quadrant has the native simple-pole
approximation with all spatial cutoff contributions included. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

theorem eventually_norm_deformedShiftVarianceContour_compact_quadrant_sub_pole_le
    {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let H₀ := 1/(16*A^2)
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
      0 < r → r ≤ 1 → (n:ℝ)^(δ-1) ≤ η₀ → (n:ℝ)^(2*δ)*η₀ < r →
      RegularAt u E₀ r η₀ 1 A → (n:ℝ)^δ*η₀ ≤ t → t ≤ (n:ℝ)^(-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ {a b ε H q T S R M L : ℝ},
        a ≤ -q → q ≤ b → 0 ≤ S → S+t ≤ T → T ≤ q → q < R →
        S+8*Real.sqrt t ≤ q → Real.sqrt t ≤ R/4 → 0 < ε → ε ≤ H → ε ≤ H₀ →
        Icc (-q) q ⊆ Icc (E₀-r/2) (E₀+r/2) → (∀ j, |eigenvalue u j| ≤ R/4) →
        0 ≤ M → 0 ≤ L →
        ∀ {f χ : ℝ → ℝ}, ContDiff ℝ 3 f → ContDiff ℝ 1 χ →
          f a=0 → deriv f a=0 → deriv (deriv f) a=0 → f b=0 → deriv f b=0 →
          deriv (deriv f) b=0 → χ H=0 → χ (-H)=0 →
          (∀ (s : Bool) (x : ℝ), x ∈ Icc a b → ‖helfferAlmostAnalytic f χ x
            (deformedShiftVarianceContourHeight ε s)‖ ≤ M) →
          (∀ s : Bool, (∫ y in Icc a b, ‖helfferAlmostAnalytic (deriv f) χ y
            (deformedShiftVarianceContourHeight ε s)‖) ≤ L) →
          (∀ (s : Bool) (y : ℝ), y ∈ Icc a b → helfferAlmostAnalytic (deriv f) χ y
             (deformedShiftVarianceContourHeight ε s) ≠ 0 → |y| ≤ S ∨ R ≤ |y|) →
          ∀ s s' : Bool,
            ‖deformedShiftVarianceContourAreaPair f f χ
                (deformedShiftVarianceContourStrip a b ε H s)
                (deformedShiftVarianceContourStrip a b ε H s')
                (deformedShiftVarianceContourActual u t) -
              deformedShiftVarianceContourQuadrantPole f (deriv f) χ (-T) T ε s s'‖ ≤
              (4*M+5*L)*L+M*(C+2*T/t)*L := by
  intro H₀
  obtain ⟨C₁,hC₁,n₁,hSame⟩ := eventually_norm_deformedShiftVarianceContour_same_horizontal_le hδ hA
  obtain ⟨C₂,hC₂,n₂,hMixed⟩ := eventually_norm_deformedShiftVarianceContour_native_mixed_horizontal_le hδ hA
  let C := C₁+C₂
  refine ⟨C,add_pos hC₁ hC₂,max n₁ n₂,?_⟩
  intro n hn hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₀ ht₁ hu a b ε H q T S R M L
    ha hb hS hST hTq hqR hGap hTR hε hεH hε₀ hNative hSpec hM hL f χ hf hχ hfa hfa' hfa''
    hfb hfb' hfb'' hχH hχm hF hG hSupport s s'
  let η := deformedShiftVarianceContourHeight ε s
  let ζ := deformedShiftVarianceContourHeight ε s'
  let F (x : ℝ) := helfferAlmostAnalytic f χ x η
  let G (x : ℝ) := helfferAlmostAnalytic (deriv f) χ x ζ
  let z (x : ℝ) := (x:ℂ)+(η:ℂ)*Complex.I
  let w (x : ℝ) := (x:ℂ)+(ζ:ℂ)*Complex.I
  let X := ∫ y in Icc a b, ∫ x in Icc a b, F x*G y*deformedShiftVarianceContourPrimitive u t (z x) (w y)
  let Y := ∫ y in Icc (-q) q, ∫ x in Icc (-q) q,
    F x*G y*deformedShiftVarianceContourWeightedPrimitive u t (z x) (w y)
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  have ht : 0 < t :=
    (mul_pos (Real.rpow_pos_of_pos hN _) ((Real.rpow_pos_of_pos hN _).trans_le hη₀)).trans_le ht₀
  have hT : 0 < T := (add_pos_of_nonneg_of_pos hS ht).trans_le hST
  have hq : 0 ≤ q := (hT.trans_le hTq).le
  have hq' : -q ≤ q := by linarith only [hq]
  have hab : a ≤ b := ha.trans (hq'.trans hb)
  have hR : 0 < R := hT.trans_le (hTq.trans hqR.le)
  have hSub : Icc (-q) q ⊆ Icc a b := fun _ hx => ⟨ha.trans hx.1,hx.2.trans hb⟩
  have hTSub : Icc (-T) T ⊆ Icc (-q) q := fun _ hx => ⟨(neg_le_neg hTq).trans hx.1,hx.2.trans hTq⟩
  have hη : |η|=ε := by cases s <;> simp [η,deformedShiftVarianceContourHeight,abs_of_pos hε]
  have hζ : |ζ|=ε := by cases s' <;> simp [ζ,deformedShiftVarianceContourHeight,abs_of_pos hε]
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf' : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hFC : Continuous F := (continuous_uncurry_helfferAlmostAnalytic hf₂ hχ.continuous).comp
    (continuous_id.prodMk continuous_const)
  have hGC : Continuous G := (continuous_uncurry_helfferAlmostAnalytic hf' hχ.continuous).comp
    (continuous_id.prodMk continuous_const)
  have hG₀ : (∫ y in Icc (-q) q, ‖G y‖) ≤ L := by
    have hI : IntegrableOn (fun y => ‖G y‖) (Icc a b) :=
      hGC.norm.continuousOn.integrableOn_compact isCompact_Icc
    exact (setIntegral_mono_set hI (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hx => hSub hx)).trans (hG s')
  have hLoc : ‖X-Y‖ ≤ (4*M+5*L)*L := by
    have hI := norm_deformedShiftVarianceContour_full_horizontal_sub_native_bulk_le hn₀ u ht hR hf₂
      hGC ha hb hq hqR (abs_pos.mp (hη.symm ▸ hε)) (abs_pos.mp (hζ.symm ▸ hε)) hTR hGap hSpec
      hfa hfa' hfb hfb' (hSupport s') (hF s)
    change ‖X-Y‖ ≤
      (4*M+5*(∫ y in Icc a b, ‖helfferAlmostAnalytic (deriv f) χ y η‖))*(∫ y in Icc a b, ‖G y‖) at hI
    refine hI.trans (mul_le_mul ?_ (hG s') (integral_nonneg fun _ => norm_nonneg _) (by positivity))
    gcongr
    exact hG s
  have hFull := deformedShiftVarianceContourAreaPair_compact_eq_primitive_horizontal hn₀ u ht hf hχ
    hab hε hεH hfa hfa' hfa'' hfb hfb' hfb'' hχH hχm s s'
  change _ = -(deformedShiftVarianceContourOrientation s*deformedShiftVarianceContourOrientation s')*X at hFull
  rw [hFull,deformedShiftVarianceContourOrientation_mul]
  by_cases hEq : s=s'
  · have hY : ‖Y‖ ≤ M*(C+2*T/t)*L := by
      have h := hSame n ((le_max_left _ _).trans hn) hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₀ ht₁ hu
        (η:=η) hNative (hη.symm ▸ hε) (hη.symm ▸ hε₀) hM hFC hGC (fun x hx => hF s x (hSub hx))
      have hW : w=z := by subst s'; rfl
      have hY' : ‖Y‖ ≤ M*C₁*(∫ y in Icc (-q) q, ‖G y‖) := by
        unfold Y
        rw [hW]
        exact h
      refine hY'.trans (mul_le_mul ?_ hG₀ (integral_nonneg fun _ => norm_nonneg _) (by positivity))
      apply mul_le_mul_of_nonneg_left _ hM
      have hTT : 0 ≤ 2*T/t := by positivity
      unfold C
      linarith only [hC₂,hTT]
    simp only [hEq,ite_true,neg_neg,one_mul,deformedShiftVarianceContourQuadrantPole,sub_zero]
    rw [show X=(X-Y)+Y by ring]
    exact (norm_add_le _ _).trans (add_le_add hLoc hY)
  · have hηζ : η≠ζ := by
      cases s <;> cases s' <;> simp [η,ζ,deformedShiftVarianceContourHeight,
        show -ε≠ε by linarith only [hε],show ε≠ -ε by linarith only [hε]] at hEq ⊢
    have hSupp₀ (y : ℝ) (hy : y ∈ Icc (-q) q) (hy₀ : G y≠0) : |y|+t ≤ T := by
      have hc := abs_le.mpr hy
      have h := (hSupport s' y (hSub hy) hy₀).resolve_right (not_le.mpr (hc.trans_lt hqR))
      exact (add_le_add h le_rfl).trans hST
    have h := hMixed n ((le_max_right _ _).trans hn) hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₀ ht₁ hu
      (η:=η) (ζ:=ζ) hNative hTSub hε hε₀ hη hζ hηζ hM hFC hGC (fun x hx => hF s x (hSub hx)) hSupp₀
    let P (y : ℝ) := ∫ x in Icc (-T) T, F x*G y*(((x-y:ℝ):ℂ)+((η-ζ:ℝ):ℂ)*Complex.I)⁻¹
    have hPole : (∫ y in Icc (-q) q, P y) = ∫ y in Icc (-T) T, P y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hTSub
      intro y hy
      have hGz : G y=0 := by
        by_contra hNeg
        have hY := hSupp₀ y hy.1 hNeg
        exact hy.2 (abs_le.mp (by linarith only [hY,ht] : |y|≤T))
      simp [P,hGz]
    change ‖Y+(∫ y in Icc (-q) q, P y)‖ ≤ M*(C₂+2*T/t)*(∫ y in Icc (-q) q, ‖G y‖) at h
    rw [hPole] at h
    have hY : ‖Y+(∫ y in Icc (-T) T, P y)‖ ≤ M*(C+2*T/t)*L := by
      refine h.trans (mul_le_mul ?_ hG₀ (integral_nonneg fun _ => norm_nonneg _) (by positivity))
      apply mul_le_mul_of_nonneg_left _ hM
      unfold C
      linarith only [hC₁]
    simp only [hEq,ite_false,deformedShiftVarianceContourQuadrantPole,neg_one_mul]
    change ‖-X-(∫ y in Icc (-T) T, P y)‖ ≤ _
    rw [show -X-(∫ y in Icc (-T) T, P y) =
      -((X-Y)+(Y+(∫ y in Icc (-T) T, P y))) by ring,norm_neg]
    exact (norm_add_le _ _).trans (add_le_add hLoc hY)

end LevyProbe
