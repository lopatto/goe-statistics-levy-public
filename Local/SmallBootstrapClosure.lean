module

public import Local.SmallBootstrapPropagation
public import Local.SmallBootstrapRectangle
public import Local.SmallMeshVariation
public import Local.SmallBootstrapResidualRate
import Local.BulkTraceMean

/-! Combine the actual pointwise estimates, stability propagation, and the spectral net. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

/-- `s1zomegammualpha`: convert the source scalar first-moment error into the
bias bound for the normalized trace. -/
theorem norm_removedTraceMeanAtCutoff_sub_le {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (j : Fin n) (E η : ℝ) (hη : 0 < η) (S : ℂ) {e : ℝ}
    (hMoment : ‖(∫ x, -Complex.I*diagonalResolvent x j E η ∂removedLawAtCutoff p law n)-S‖ ≤ e) :
    ‖(∫ x, traceResolvent x E η ∂removedLawAtCutoff p law n)-Complex.I*S‖ ≤ e := by
  have hEq := integral_removedLawAtCutoff_rotatedDiagonal_eq_rotatedTraceMean p law j E η hη
  rw [hEq] at hMoment
  have h : Complex.I*(-Complex.I) = 1 := by simp [mul_neg,Complex.I_mul_I]
  have hNorm := calc
    ‖Complex.I*((-Complex.I)*(∫ x, traceResolvent x E η ∂removedLawAtCutoff p law n)-S)‖ =
      ‖(-Complex.I)*(∫ x, traceResolvent x E η ∂removedLawAtCutoff p law n)-S‖ := by rw [norm_mul,Complex.norm_I,one_mul]
    _ ≤ e := hMoment
  rwa [mul_sub,← mul_assoc,h,one_mul] at hNorm

theorem norm_smallTraceMean_sub_le {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (j : Fin n) (E η : ℝ) (hη : 0 < η) (S : ℂ) {e : ℝ}
    (hMoment : ‖(∫ x, -Complex.I*diagonalResolvent x j E η ∂removedLaw p law n)-S‖ ≤ e) :
    ‖(∫ x, traceResolvent x E η ∂removedLaw p law n)-Complex.I*S‖ ≤ e := by
  simpa only [removedLawAtCutoff_project] using
    norm_removedTraceMeanAtCutoff_sub_le p.toRemovalCutoff law j E η hη S hMoment

/-- `localsmallalpha`, `localsmallalpha3`: the original near-zero rectangle
follows from the fixed-height start, the positive stable branch, and its
pointwise recovered estimates under the named moment assumptions. -/
theorem smallRectangle_and_moments_of_recovery {α δ ε κ radius H lo hi : ℝ} (hα : α ∈ Ioo 0 2)
    (hδ : 0 < δ) (hδ₁ : δ < 1/2) (hε : 0 < ε) (hRadius : 0 < radius) (hH : 0 < H) (hlo : lo ≤ hi)
    (hκ : 0 < κ) (hκδ : κ < δ) (p : RemovalCutoff α) (law : EntryLaw α) :
    let β := α/2
    let s := β*(1-δ)
    let hβ := half_pos hα.1
    let hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
    let hs : 0 < s := mul_pos hβ (by linarith)
    let Γ := Real.Gamma (1-β)
    ∀ (Ω₀ : AngularProfilePair) (Ω : ℝ → ℝ → AngularProfilePair) (J : ℝ → ℝ → ℂ),
    (∀ E ∈ Icc lo hi, ∀ η ∈ Ioc 0 H, ‖Ω E η-Ω₀‖ ≤ radius/8 ∧
      2*Γ*ε ≤ smallAngularMidpoint (Ω E η) ∧ ‖J E η‖ ≤ ε⁻¹/4) →
    (∀ᶠ n : ℕ in atTop, ∀ (j : Fin n), ∀ E ∈ Icc lo hi,
      SmallBootstrapAdmissible hβ hβ₁ hs (removedLawAtCutoff p law n) j E H hH (Ω E H) ε radius) →
    (∃ A > 0, ∀ᶠ n : ℕ in atTop, ∀ (j : Fin n), ∀ E ∈ Icc lo hi,
      ∀ η (hη : 0 < η), (n:ℝ)^(δ-1/2) ≤ η → η ≤ H →
      let P := removedLawAtCutoff p law n
      SmallBootstrapAdmissible hβ hβ₁ hs P j E η hη (Ω E η) ε radius →
      let k := (n:ℝ)^(-κ)
      ‖smallAngularMean hβ hβ₁ hs P j E η hη-Ω E η‖ ≤ k ∧
      ‖(∫ x, traceResolvent x E η ∂P)-stieltjes α ((E:ℂ)+Complex.I*(η:ℂ))‖ ≤ k/2 ∧
      ‖(smallDiagonalSecondMoment P j E η:ℂ)-J E η‖ ≤ k ∧
      P.real {x | ∃ i : Fin n, A*(Real.log n)^A < ‖diagonalResolvent x i E η‖} ≤
        A*Real.exp (-(Real.log n)^2/A)) →
    (∀ᶠ n : ℕ in atTop, ∀ (j : Fin n), ∀ E ∈ Icc lo hi,
      ∀ η (hη : 0 < η), (n : ℝ)^(δ-1/2) ≤ η → η ≤ H →
      let P := removedLawAtCutoff p law n
      ‖smallAngularMean hβ hβ₁ hs P j E η hη - Ω E η‖ ≤ (n : ℝ)^(-κ) ∧
      ‖(smallDiagonalSecondMoment P j E η : ℂ) - J E η‖ ≤ (n : ℝ)^(-κ)) ∧
    SmallRemovalRectangleBounds p law (Icc lo hi) (1/2-δ) H κ := by
  intro β s hβ hβ₁ hs Γ Ω₀ Ω J hTube hSeed hRec
  obtain ⟨A,hA,hRec⟩ := hRec
  let a := min (radius/4) (Γ*ε/2)
  let d₀ := min a (ε⁻¹/4)
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hd₀ : 0 < d₀ := lt_min ha (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (max H 1)
  have hL₀ : 0 < L := Nat.cast_pos.mp (zero_lt_one.trans ((le_max_right _ _).trans_lt hL))
  have hLH : H ≤ (L:ℝ) := (le_max_left _ _).trans hL.le
  have hSmall := ((tendsto_rpow_neg_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually_lt_const hd₀
  have hVar := eventually_smallMeshVariation hα hδ hδ₁ ha (show 0 < ε⁻¹/2 by positivity)
  have hAll : ∀ᶠ n : ℕ in atTop, ∀ (j : Fin n), ∀ E ∈ Icc lo hi,
      ∀ η (hη : 0 < η), (n : ℝ)^(δ-1/2) ≤ η → η ≤ H →
      let P := removedLawAtCutoff p law n
      let k := (n : ℝ)^(-κ)
      ‖smallAngularMean hβ hβ₁ hs P j E η hη - Ω E η‖ ≤ k ∧
      ‖(∫ x, traceResolvent x E η ∂P)-stieltjes α ((E:ℂ)+Complex.I*(η:ℂ))‖ ≤ k/2 ∧
      ‖(smallDiagonalSecondMoment P j E η : ℂ) - J E η‖ ≤ k ∧
      P.real {x | ∃ i : Fin n, A*(Real.log n)^A < ‖diagonalResolvent x i E η‖} ≤
        A*Real.exp (-(Real.log n)^2/A) := by
    filter_upwards [hSeed,hRec,hSmall,hVar] with n hSeed hRec hSmall hVar
    intro j E hE η hη hFloor hCeiling P k
    have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    let low := (n : ℝ)^(δ-1/2)
    have hlow : 0 < low := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
    have hη' : η ∈ Icc low H := ⟨hFloor,hCeiling⟩
    have hK : k ≤ d₀ := by simpa only [k,Function.comp_apply] using hSmall.le
    have hRecovered (v : ℝ) (hv : v ∈ Icc low H)
        (hAd : SmallBootstrapAdmissible hβ hβ₁ hs P j E v (hlow.trans_le hv.1) (Ω E v) ε radius) :
        ‖smallAngularMean hβ hβ₁ hs P j E v (hlow.trans_le hv.1)-Ω E v‖ ≤ a ∧
        smallDiagonalSecondMoment P j E v ≤ ε⁻¹/2 := by
      obtain ⟨hΓ',_,hJ,_⟩ := hRec j E hE v (hlow.trans_le hv.1) hv.1 hv.2 hAd
      have hJlim := (hTube E hE v ⟨hlow.trans_le hv.1,hv.2⟩).2.2
      have hJ₁ := norm_add_le ((smallDiagonalSecondMoment P j E v:ℂ)-J E v) (J E v)
      rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hJ₁
      have hJK : k ≤ ε⁻¹/4 := hK.trans (min_le_right _ _)
      have hJA := le_abs_self (smallDiagonalSecondMoment P j E v)
      exact ⟨hΓ'.trans (hK.trans (min_le_left _ _)), by linarith only [hJ₁,hJ,hJlim,hJK,hJA]⟩
    have hMove (v w : ℝ) (hv : v ∈ Icc low H) (hw : w ∈ Icc low H) (hDist : |w-v| ≤ (n:ℝ)^(-5:ℝ)) :
        ‖smallAngularMean hβ hβ₁ hs P j E w (hlow.trans_le hw.1)-
          smallAngularMean hβ hβ₁ hs P j E v (hlow.trans_le hv.1)‖ ≤ a ∧
        |smallDiagonalSecondMoment P j E w-smallDiagonalSecondMoment P j E v| ≤ ε⁻¹/2 := by
      apply hVar P j E E w v hw.1 hv.1 (hlow.trans_le hw.1) (hlow.trans_le hv.1)
      have he : ((E:ℂ)+Complex.I*(w:ℂ))-((E:ℂ)+Complex.I*(v:ℂ)) = Complex.I*((w-v:ℝ):ℂ) := by push_cast; ring
      rw [he,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact hDist.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    have hTube' (v : ℝ) (hv : v ∈ Icc low H) :
        ‖Ω E v-Ω₀‖ ≤ radius/8 ∧ 2*Γ*ε ≤ smallAngularMidpoint (Ω E v) :=
      ⟨(hTube E hE v ⟨hlow.trans_le hv.1,hv.2⟩).1,(hTube E hE v ⟨hlow.trans_le hv.1,hv.2⟩).2.1⟩
    have hAd := smallBootstrap_admissible_of_seed hβ hβ₁ hs hn hL₀ (by linarith only [hLH,hlow])
      hlow (hη'.1.trans hη'.2) P j Ω₀ (Ω E) hTube' (hSeed j E hE) hRecovered hMove η hη'
    exact hRec j E hE η hη hη'.1 hη'.2 hAd
  refine ⟨hAll.mono (fun n h j E hE η hη hLow hHigh =>
    let hb := h j E hE η hη hLow hHigh
    ⟨hb.1,hb.2.2.1⟩),?_⟩
  apply smallRemovalRectangleBounds_of_smallPointwise hα p law hlo (by linarith) (by linarith) hH
    hκ.le (by linarith)
  let B := max 4 A
  have hB : 0 < B := (by norm_num : (0:ℝ)<4).trans_le (le_max_left _ _)
  have hTrace := eventually_smallBootstrap_traceDeviation_at_rate hκδ
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  refine ⟨B,hB,?_⟩
  filter_upwards [hAll,hTrace,hlog,eventually_ge_atTop (1:ℕ)]
    with n hAll hTrace hlog hn₁
  intro E hE η hη
  have hn : 0 < n := by omega
  let j : Fin n := ⟨0,hn⟩
  let P := removedLawAtCutoff p law n
  let low := (n : ℝ)^(δ-1/2)
  let k := (n : ℝ)^(-κ)
  have hlow : 0 < low := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hη' : η ∈ Icc low H := by simpa only [low,neg_sub] using hη
  have hη₀ := hlow.trans_le hη'.1
  obtain ⟨_,hBias,_,hDiag⟩ := hAll j E hE η hη₀ hη'.1 hη'.2
  have hB₄ : 4 ≤ B := le_max_left _ _
  have hBA : A ≤ B := le_max_right _ _
  have hTail := measureReal_removedLawAtCutoff_traceDeviation_le p law hn E η hη₀
  have hThresh := hTrace η hη₀ hη'.1
  have hExp (b : ℝ) (hb : 0 < b) (hbB : b ≤ B) :
      Real.exp (-(Real.log n)^2/b) ≤ Real.exp (-(Real.log n)^2/B) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hb hbB
  have hk : 0 ≤ k := by unfold k; positivity
  constructor
  · refine (measureReal_mono ?_).trans (hTail.trans ?_)
    · intro x hx
      by_contra hbad
      have hNorm := norm_add_le (traceResolvent x E η-∫ y, traceResolvent y E η ∂P)
        ((∫ y, traceResolvent y E η ∂P)-stieltjes α ((E:ℂ)+Complex.I*(η:ℂ)))
      rw [sub_add_sub_cancel] at hNorm
      have hObs := (le_of_not_gt hbad).trans hThresh
      change B*k < ‖traceResolvent x E η-stieltjes α ((E:ℂ)+Complex.I*(η:ℂ))‖ at hx
      linarith only [hx,hNorm,hObs,hBias,mul_le_mul_of_nonneg_right hB₄ hk,hk]
    · simpa only [div_one] using mul_le_mul hB₄ (hExp 1 one_pos (by linarith)) (Real.exp_nonneg _) hB.le
  · refine (measureReal_mono ?_).trans (hDiag.trans
      (mul_le_mul hBA (hExp A hA hBA) (Real.exp_nonneg _) hB.le))
    rintro x ⟨i,hi⟩
    have hlog' : 1 ≤ Real.log (n:ℝ) := hlog
    refine ⟨i,(mul_le_mul hBA (Real.rpow_le_rpow_of_exponent_le hlog' hBA)
      (Real.rpow_nonneg (zero_le_one.trans hlog') _) hB.le).trans_lt hi⟩

theorem removalLocalLaw_of_smallRecovery {α δ ε radius H lo hi : ℝ} (hα : α ∈ Ioo 0 2)
    (hδ : 0 < δ) (hδ₁ : δ < 1/2) (hε : 0 < ε) (hRadius : 0 < radius) (hH : 0 < H) (hlo : lo ≤ hi)
    (p : Cutoffs α) (law : EntryLaw α) :
    let β := α/2
    let s := β*(1-δ)
    let hβ := half_pos hα.1
    let hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
    let hs : 0 < s := mul_pos hβ (by linarith)
    let Γ := Real.Gamma (1-β)
    ∀ (Ω₀ : AngularProfilePair) (Ω : ℝ → ℝ → AngularProfilePair) (J : ℝ → ℝ → ℂ),
    (∀ E ∈ Icc lo hi, ∀ η ∈ Ioc 0 H, ‖Ω E η-Ω₀‖ ≤ radius/8 ∧
      2*Γ*ε ≤ smallAngularMidpoint (Ω E η) ∧ ‖J E η‖ ≤ ε⁻¹/4) →
    (∀ᶠ n : ℕ in atTop, ∀ (j : Fin n), ∀ E ∈ Icc lo hi,
      SmallBootstrapAdmissible hβ hβ₁ hs (removedLaw p law n) j E H hH (Ω E H) ε radius) →
    (∃ A > 0, ∀ᶠ n : ℕ in atTop, ∀ (j : Fin n), ∀ E ∈ Icc lo hi,
      ∀ η (hη : 0 < η), (n:ℝ)^(δ-1/2) ≤ η → η ≤ H →
      let P := removedLaw p law n
      SmallBootstrapAdmissible hβ hβ₁ hs P j E η hη (Ω E η) ε radius →
      let k := (n:ℝ)^(-α*δ/8)
      ‖smallAngularMean hβ hβ₁ hs P j E η hη-Ω E η‖ ≤ k ∧
      ‖(∫ x, traceResolvent x E η ∂P)-stieltjes α ((E:ℂ)+Complex.I*(η:ℂ))‖ ≤ k/2 ∧
      ‖(smallDiagonalSecondMoment P j E η:ℂ)-J E η‖ ≤ k ∧
      P.real {x | ∃ i : Fin n, A*(Real.log n)^A < ‖diagonalResolvent x i E η‖} ≤
        A*Real.exp (-(Real.log n)^2/A)) →
    RemovalLocalLaw p law (Icc lo hi) (1/2-δ) H (α*δ/8) id := by
  intro β s hβ hβ₁ hs Γ Ω₀ Ω J hTube hSeed hRec
  let κ := α*δ/8
  have hκ : 0 < κ := div_pos (mul_pos hα.1 hδ) (by norm_num)
  have hκδ : κ < δ := by
    dsimp [κ]
    nlinarith only [mul_pos (sub_pos.mpr hα.2) hδ,hδ]
  apply (smallRemovalRectangleBounds_project p law (Icc lo hi) (1/2-δ) H κ).mp
  have hResult := smallRectangle_and_moments_of_recovery hα hδ hδ₁ hε hRadius hH hlo
    hκ hκδ p.toRemovalCutoff law Ω₀ Ω J hTube
    (by simpa only [removedLawAtCutoff_project] using hSeed)
    (by simpa only [removedLawAtCutoff_project, κ, show -(α*δ/8) = -α*δ/8 by ring] using hRec)
  exact hResult.2

end LevyProbe
