module

public import Gaussian.DeformedShiftNativeLoopNumerics
public import Gaussian.DeformedShiftNativeSchurEvent
public import Gaussian.DeformedShiftCavityRadiusBudget
public import Gaussian.DeformedShiftExpectedLoopStability
public import Gaussian.DeformedShiftT1MeasuredClipped

/-! One actual measured native cavity law and the site-specific Schur
events supply the full loop budgets on the clipped contour. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The original deformed start and short-time window supply all the
common measured bounds, even when the horizontal bulk width shrinks. -/
theorem eventually_exists_deformedShift_native_loop_events
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let H := 1/(16*A^2)
    let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
    ∃ W > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      0 < n ∧ ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        let μ := gaussianFrom u t
        let N := (n : ℝ)
        let K := W*N^δ+2
        0 < t ∧ ∃ G : Set (UpperEntries n), MeasurableSet G ∧
          μ.real Gᶜ ≤ N^(-32:ℝ) ∧
          ∀ (z : ℂ), z.re ∈ Icc (E₀-r/4) (E₀+r/4) →
            2*N^(4*δ-1) ≤ |z.im| → |z.im| ≤ H/2 →
            let a := |z.im|
            let R := min (a/2) (r/4)
            let L := a+t*(1/A)/2
            let d := C*N^δ*deformedShiftSchurScale N t a
            let E (i : Fin n) := ∫ w, deformedShiftSchurDenominator w i z.re z.im ∂μ
            0 < a ∧ a ≤ 1 ∧ 1 ≤ N*a ∧ K ≤ N*a ∧ 0 < R ∧ R ≤ a/2 ∧
            (a ≤ 2*R ∨ t ≤ 4*R) ∧ (2*K/(N*a*R))^2 ≤ 4/(N*a^3) ∧
            1/A ≤ |(deformedFreeStieltjesComplex u t z).im| ∧
            |(deformedFreeStieltjesComplex u t z).im| ≤ A ∧
            ‖1+(t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ b⁻¹ ∧
            b/2 ≤ ‖1-deformedShiftExpectedSchurResponse u t z‖ ∧
            μ.real Gᶜ ≤ (a/N)^16 ∧ K/(N*a)+2/a*μ.real Gᶜ ≤ (1/A)/2 ∧
            (∀ w ∈ G, ∀ i : Fin n, ∀ v ∈ insert z (Metric.closedBall z R),
              ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
                K/(N*|v.im|)) ∧
            d ≤ L/2 ∧ (∀ i, L ≤ ‖E i‖) ∧
            ∃ S : Fin n → Set (UpperEntries n),
              ∀ i, MeasurableSet (S i) ∧ μ.real (S i)ᶜ ≤ N^(-32:ℝ) ∧ μ.real (S i)ᶜ ≤ (a/L)^8 ∧
                ∀ w ∈ S i, ‖deformedShiftSchurDenominator w i z.re z.im-E i‖ ≤ d ∧
                  L/2 ≤ ‖deformedShiftSchurDenominator w i z.re z.im‖ := by
  intro H b
  let c := 1/A
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := by unfold b; exact lt_min zero_lt_one (by positivity)
  have hb₁ : b ≤ 1 := min_le_left _ _
  have hH : 0 < H := by unfold H; positivity
  have hH₁ : H ≤ 1 := by
    unfold H
    exact (div_le_one (by positivity)).2 (by linarith only [one_le_pow₀ hA.le (n := 2)])
  obtain ⟨W,hW,hLL⟩ := eventually_exists_gaussianFrom_native_minor_localLaw hδ hδ₄ hA hδ
    (D := 32) (by norm_num)
  obtain ⟨C,hC,hS⟩ := eventually_exists_gaussianFrom_native_schur_event hδ hδ₄ hA
    (D := 32) (by norm_num)
  obtain ⟨nD,hDen⟩ := eventually_deformedShift_native_density hδ hA
  obtain ⟨nS,hStab⟩ := eventually_deformedShift_native_stability hδ hA
  have hNumeric := eventually_deformedShift_native_loop_numeric_budgets hδ hW.le hc hb
  have hNinf := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPower : Tendsto (fun n : ℕ => (n : ℝ)^δ) atTop atTop := (tendsto_rpow_atTop hδ).comp hNinf
  refine ⟨W,hW,C,hC,?_⟩
  filter_upwards [hLL,hS,eventually_ge_atTop (max nD nS),hNumeric,eventually_gt_atTop (0:ℕ),
    hPower.eventually_ge_atTop (16*(W+2)^2)] with n hLL hS hnE hNumeric hn hLarge
  refine ⟨hn,?_⟩
  intro u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu μ N K
  let P := N^δ
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by change 1 ≤ (n : ℝ); exact_mod_cast (Nat.succ_le_of_lt hn)
  have hP : 1 ≤ P := Real.one_le_rpow hN₁ hδ.le
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hK : 0 ≤ K := by unfold K; positivity
  have hNneg : N^(-δ) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hδ] : -δ ≤ 0)
  have htr₂ : t ≤ r^2 := ht₂.trans (mul_le_of_le_one_left (sq_nonneg _) hNneg)
  have htr : t ≤ (n : ℝ)^(-δ)*r := ht₂.trans (mul_le_mul_of_nonneg_left
    (by nlinarith only [mul_nonneg hr.le (sub_nonneg.2 hr₁)]) (Real.rpow_nonneg hN.le _))
  obtain ⟨ht,hStable⟩ := hStab n ((le_max_right _ _).trans hnE) hn u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ htr hu
  obtain ⟨_,hDensity⟩ := hDen n ((le_max_left _ _).trans hnE) hn u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ htr hu
  obtain ⟨G,hG,hProb,hLoc⟩ := hLL u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ htr hu
  refine ⟨ht,G,hG,hProb,?_⟩
  intro z hzE hzLo hzHi a R L d E
  have ha : 0 < a := (mul_pos (by norm_num) (Real.rpow_pos_of_pos hN _)).trans_le hzLo
  have hz := abs_pos.mp ha
  have hHa : a ≤ H := hzHi.trans (half_le_self hH.le)
  have hha : a ≤ 1/2 := hzHi.trans (div_le_div_of_nonneg_right hH₁ (by norm_num))
  have ha₁ : a ≤ 1 := hHa.trans hH₁
  have hEbig : z.re ∈ Icc (E₀-r/2) (E₀+r/2) := by
    exact ⟨by linarith only [hzE.1,hr],by linarith only [hzE.2,hr]⟩
  have hRcont : Metric.closedBall z R ⊆ deformedShiftNativeRectangle n E₀ r δ H :=
    closedBall_clip_cavityRadius_subset_nativeRectangle hzE hzLo hzHi
  obtain ⟨hR,hRη,hClip⟩ := deformedShift_T1_clippedRadius_properties ha hr hr₁ htr₂
  have hzRect : z ∈ deformedShiftNativeRectangle n E₀ r δ H := hRcont (Metric.mem_closedBall_self hR.le)
  have hL : 0 < L := by unfold L; positivity
  have ht₀ : t ≤ 1 := htr₂.trans (by nlinarith only [hr,hr₁,mul_nonneg hr.le (sub_nonneg.2 hr₁)])
  have hc₁ : c ≤ 1 := (div_le_one hA₀).2 hA.le
  have hL₁ : L ≤ 1 := by
    change a+t*c/2 ≤ 1
    have hcT : t*c ≤ 1 := (mul_le_of_le_one_right ht.le hc₁).trans ht₀
    linarith only [hha,hcT]
  obtain ⟨hNa,hKsize,hG16,_,hMean⟩ := hNumeric (a := a) (L := L) hzLo hL hL₁ measureReal_nonneg hProb
  obtain ⟨hDenLo,hDenHi⟩ := hDensity z hEbig ha hHa
  obtain ⟨hFreeStab,hResp,_⟩ := hStable z hEbig ha hHa
  have hStab' := deformedShift_expectedSchurResponse_stability_le hn u hu ht hz hc hK hb hb₁
    hDenLo hFreeStab hG (fun w hw i => (hLoc w hw z hzRect).2 i) (hMean.trans (min_le_right _ _))
  have hLoc' (w : UpperEntries n) (hw : w ∈ G) (i : Fin n) (v : ℂ)
      (hv : v ∈ insert z (Metric.closedBall z R)) :
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤ K/(N*|v.im|) := by
    rcases mem_insert_iff.1 hv with hv | hv
    · subst v
      exact (hLoc w hw z hzRect).2 i
    · exact (hLoc w hw v (hRcont hv)).2 i
  have h4 : P^4 ≤ N*a := by
    have he : P^4 = N*N^(4*δ-1) := by
      unfold P
      rw [← Real.rpow_mul_natCast hN.le]
      conv_rhs => arg 1; rw [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      congr 1
      push_cast
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (Real.rpow_nonneg hN.le _) (by norm_num)).trans hzLo) hN.le
  have h2 : P^2 ≤ N*t := by
    have he : P^2 = N*(P*N^(δ-1)) := by
      unfold P
      rw [← Real.rpow_mul_natCast hN.le,← Real.rpow_add hN]
      conv_rhs => arg 1; rw [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      congr 1
      push_cast
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hη₀ hP₀.le).trans ht₁) hN.le
  have hT : P*t ≤ r^2 := by
    refine (mul_le_mul_of_nonneg_left ht₂ hP₀.le).trans_eq ?_
    change N^δ*(N^(-δ)*r^2) = r^2
    rw [← mul_assoc,← Real.rpow_add hN,add_neg_cancel,Real.rpow_zero,one_mul]
  obtain ⟨hV,hWidth⟩ := deformedShift_cavityRadius_native_powers hN hW.le hP hLarge h4 h2 hT
  have hWard : (2*K/(N*a*R))^2 ≤ 4/(N*a^3) :=
    deformedShift_cavityRadius_square_le_ward hN ha ha₁ hr hV hWidth
  have hActual (i : Fin n) := hS u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ htr hu z hzRect i
  have hAny (i : Fin n) := (hActual i).2.2
  choose S hSm hSp hSf using hAny
  let i₀ : Fin n := ⟨0,hn⟩
  refine ⟨ha,ha₁,hNa,hKsize,hR,hRη,hClip,hWard,hDenLo,hDenHi,hResp,hStab',hG16,
    hMean.trans (min_le_left _ _),hLoc',(hActual i₀).2.1,fun i => (hActual i).1,S,?_⟩
  intro i
  have hP₈ := (hNumeric (a := a) (L := L) hzLo hL hL₁ measureReal_nonneg (hSp i)).2.2.2.1
  exact ⟨hSm i,hSp i,hP₈,hSf i⟩

end LevyProbe
