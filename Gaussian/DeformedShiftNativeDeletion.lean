module

public import Gaussian.DeformedShiftNativeMinorLaw
public import Gaussian.DeformedShiftNativeDensity
public import Gaussian.DeformedShiftDeletionClippedRate
public import Gaussian.DeformedShiftCavityRadiusBudget
public import Gaussian.DeformedShiftDenominatorSizes
public import Gaussian.DeformedShiftGoodDenominator

/-! The original native Gaussian regularity implies the centered deletion trace rate.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

private theorem eventually_exp_neg_nat_rpow_le_inv_cube {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-((n : ℝ)^δ)) ≤ 1/(n : ℝ)^3 := by
  have hPower : Tendsto (fun n : ℕ => (n : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hLim : Tendsto (fun n : ℕ => (n : ℝ)^3*Real.exp (-((n : ℝ)^δ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/δ) 1 zero_lt_one).comp hPower
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    simp only [Function.comp_apply,one_mul,neg_mul,← Real.rpow_mul hN.le,
      show δ*(3/δ)=3 by field_simp]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  filter_upwards [eventually_gt_atTop (0 : ℕ),hLim.eventually_lt_const (show (0:ℝ) < 1 by norm_num)] with n hn h
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  exact (le_div_iff₀ (pow_pos hN _)).2 (by simpa only [mul_comm] using h.le)

/-- The local-law circle can use either the half-height radius or the
radius clipped by the original horizontal bulk window. The quadratic
time bound supplies the clipped radius budget. -/
theorem eventually_deformedShift_native_deletionTrace_ward_of_window
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let H := 1/(16*A^2)
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ z : ℂ, z.re ∈ Icc (E₀-r/4) (E₀+r/4) →
        2*(n : ℝ)^(4*δ-1) ≤ |z.im| → (|z.im| ≤ r/2 ∨ t ≤ (n : ℝ)^(-δ)*r^2) → |z.im| ≤ H/2 →
        ∀ i : Fin n,
          let μ := gaussianFrom u t
          let D (w : UpperEntries n) := (n : ℂ)*
            (traceResolvent w z.re z.im-normalizedMinorResolventTrace w i z.re z.im)
          (∫ w, ‖D w-(∫ v, D v ∂μ)‖^2 ∂μ) ≤ C/((n : ℝ)*|z.im|^3) := by
  intro H
  let c := 1/A
  let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
  let S := b⁻¹
  let κ := c/2
  let X := 3*(7+(4*Real.exp 1*(200000 : ℝ)^2)*(A+2))
  let Y := 4*(A+2)+58
  let C := 2*Y*(κ⁻¹)^2+2*S^2*X*(κ⁻¹+(κ⁻¹)^2)+(2+S)^2
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := by unfold b; exact lt_min zero_lt_one (by positivity)
  have hS : 0 < S := inv_pos.2 hb
  have hκ : 0 < κ := half_pos hc
  have hC : 0 < C := by unfold C X Y; positivity
  obtain ⟨W,hW,hLL⟩ := eventually_exists_gaussianFrom_native_minor_localLaw hδ hδ₄ hA hδ (D := 3) (by norm_num)
  obtain ⟨nD,hDen⟩ := eventually_deformedShift_native_density hδ hA
  obtain ⟨nS,hStab⟩ := eventually_deformedShift_native_stability hδ hA
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPower : Tendsto (fun n : ℕ => (n : ℝ)^δ) atTop atTop := (tendsto_rpow_atTop hδ).comp hN
  refine ⟨C,hC,?_⟩
  filter_upwards [hLL,eventually_ge_atTop (max nD nS),eventually_gt_atTop (0:ℕ),
    hN.eventually_ge_atTop (5:ℝ),hN.eventually_ge_atTop (6/c),
    hPower.eventually_ge_atTop (1:ℝ),hPower.eventually_ge_atTop (W+2),
    hPower.eventually_ge_atTop (6*(W+2)/c),hPower.eventually_ge_atTop ((12*Real.sqrt 2/c)^2),
    hPower.eventually_ge_atTop (1200000*Real.sqrt (A+1)/c),
    hPower.eventually_ge_atTop (16*(W+2)^2),
    eventually_exp_neg_nat_rpow_le_inv_cube hδ]
    with n hLL hnDS hn hn₅ hnlarge hPower₁ hPower₂ hPower₃ hPower₄ hPower₅ hPowerR hExp
  intro u E₀ r η₀ t hr hr₁ hη₀ hWindow hReg ht₁ ht₂ hu z hzE hzLow hzR hzH i
  let a := |z.im|
  let K := W*(n : ℝ)^δ+2
  let power := (n : ℝ)^δ
  let L := Real.sqrt power
  have hN₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n : ℝ) := (by norm_num : (1:ℝ) ≤ 5).trans hn₅
  have ha : 0 < a := (mul_pos (by norm_num) (Real.rpow_pos_of_pos hN₀ _)).trans_le hzLow
  have hz := abs_pos.mp ha
  have hH₀ : 0 < H := by unfold H; positivity
  have hH₁ : H ≤ 1 := by
    unfold H
    refine (div_le_one (by positivity)).2 ?_
    have hA₂ : 1 ≤ A^2 := one_le_pow₀ hA.le
    linarith only [hA₂]
  have ha₁ : a ≤ 1 := hzH.trans ((half_le_self hH₀.le).trans hH₁)
  let R := min (a/2) (r/4)
  have hR : 0 < R := lt_min (half_pos ha) (by positivity)
  have hzEH : z.re ∈ Icc (E₀-r/2) (E₀+r/2) :=
    ⟨by linarith only [hzE.1,hr],by linarith only [hzE.2,hr]⟩
  have hzH' : a ≤ H := by linarith only [hzH,ha]
  obtain ⟨ht,hD⟩ := hDen n ((le_max_left _ _).trans hnDS) hn u E₀ r η₀ t hr hr₁ hη₀ hWindow hReg ht₁ ht₂ hu
  obtain ⟨_,hSt⟩ := hStab n ((le_max_right _ _).trans hnDS) hn u E₀ r η₀ t hr hr₁ hη₀ hWindow hReg ht₁ ht₂ hu
  obtain ⟨G,hG,hProb,hLocal⟩ := hLL u E₀ r η₀ t hr hr₁ hη₀ hWindow hReg ht₁ ht₂ hu
  have hD₀ := hD z hzEH ha hzH'
  have hSt₀ := (hSt z hzEH ha hzH').2.1
  let p := (gaussianFrom u t).real Gᶜ
  have hPow₁ (q : ℝ) : (n : ℝ)*(n : ℝ)^(q-1) = (n : ℝ)^q := by
    have h := Real.rpow_add hN₀ 1 (q-1)
    rw [Real.rpow_one,show (1+(q-1))=q by ring] at h
    exact h.symm
  have hnt : power^2 ≤ (n : ℝ)*t := by
    calc
      _ = (n : ℝ)*(power*(n : ℝ)^(δ-1)) := by rw [mul_left_comm,hPow₁,pow_two]
      _ ≤ (n : ℝ)*(power*η₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη₀ (by positivity)) hN₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_left ht₁ hN₀.le
  have hna : power^4 ≤ (n : ℝ)*a := by
    calc
      _ = (n : ℝ)*(n : ℝ)^(4*δ-1) := by
        rw [hPow₁,← Real.rpow_mul_natCast hN₀.le]
        congr 1
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((by
        have h := Real.rpow_pos_of_pos hN₀ (4*δ-1)
        linarith only [h] : (n : ℝ)^(4*δ-1) ≤ 2*(n : ℝ)^(4*δ-1)).trans hzLow) hN₀.le
  have hNη : 1 ≤ (n : ℝ)*a := (one_le_pow₀ hPower₁).trans hna
  have hP₃ : p ≤ 1/(n : ℝ)^3 := by
    refine hProb.trans_eq ?_
    rw [Real.rpow_neg hN₀.le,one_div,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  have hP : p ≤ a/(n : ℝ) := by
    have hInv : 1/(n : ℝ) ≤ a := (div_le_iff₀ hN₀).2 (by simpa only [mul_comm] using hNη)
    calc
      _ ≤ 1/(n : ℝ)^3 := hP₃
      _ ≤ 1/(n : ℝ)^2 := div_le_div_of_nonneg_left zero_le_one (pow_pos hN₀ _)
        (pow_le_pow_right₀ hN₁ (by decide))
      _ = (1/(n : ℝ))/(n : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hInv hN₀.le
  have hLoc : ∀ w ∈ G, ∀ v ∈ insert z (Metric.sphere z R),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|) := by
    intro w hw v hv
    have hv' : v ∈ Metric.closedBall z R := by
      rcases mem_insert_iff.mp hv with rfl | h
      · exact Metric.mem_closedBall_self hR.le
      · exact Metric.sphere_subset_closedBall h
    exact (hLocal w hw v (closedBall_clip_cavityRadius_subset_nativeRectangle hzE hzLow hzH hv')).2 i
  have hK : 0 ≤ K := by unfold K; positivity
  have hRSize : (2*K/((n : ℝ)*a*R))^2 ≤ 4/((n : ℝ)*a^3) := by
    rcases hzR with hzSmall | hzQuad
    · have hHalf : R = a/2 := min_eq_left (by linarith only [hzSmall])
      have hKa : K ≤ (W+2)*power := by
        change W*power+2 ≤ (W+2)*power
        nlinarith only [hPower₁]
      have hK₄ : 4*K^2 ≤ (n : ℝ)*a := by
        calc
          _ ≤ 4*((W+2)*power)^2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK hKa 2) (by norm_num)
          _ = (4*(W+2)^2)*power^2 := by ring
          _ ≤ power*power^2 := mul_le_mul_of_nonneg_right
            (by nlinarith only [hPowerR,sq_nonneg (W+2)]) (sq_nonneg _)
          _ = power^3 := by ring
          _ ≤ power^4 := pow_le_pow_right₀ hPower₁ (by decide)
          _ ≤ _ := hna
      rw [hHalf]
      calc
        _ = (4*(4*K^2))/((n : ℝ)^2*a^4) := by
          field_simp [hN₀.ne',ha.ne']
          ring
        _ ≤ (4*((n : ℝ)*a))/((n : ℝ)^2*a^4) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK₄ (by norm_num)) (by positivity)
        _ = _ := by field_simp [hN₀.ne',ha.ne']
    · have hp : 0 < power := Real.rpow_pos_of_pos hN₀ _
      have hQ : power*t ≤ r^2 := by
        have hT := mul_le_mul_of_nonneg_left hzQuad hp.le
        rw [Real.rpow_neg hN₀.le,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at hT
        exact hT
      obtain ⟨hV,hW₀⟩ := deformedShift_cavityRadius_native_powers hN₀ hW.le hPower₁ hPowerR hna hnt hQ
      exact deformedShift_cavityRadius_square_le_ward hN₀ ha ha₁ hr hV hW₀
  have hLocZ := fun w hw => hLoc w hw z (mem_insert _ _)
  have hSizes := deformedShift_native_denominator_sizes hN₀ ha ht hA₀.le hW.le hc
    hPower₁ hPower₂ hPower₃ hPower₄ hPower₅ hnt hna hP hnlarge
  obtain ⟨hKsq,hMeanSmall,hSmall⟩ := hSizes
  have hL : 1 ≤ L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hPower₁
  obtain ⟨J,hJ,_,hJp,hFloor⟩ := exists_good_deformedShiftSchurDenominator_floor u hu i ht hz
    hc hA₀.le hK hL hD₀.1 hD₀.2 hG hLocZ hSmall
  have hPH : (gaussianFrom u t).real Jᶜ ≤ 1/((n : ℝ)*a) := by
    calc
      _ ≤ p+4*Real.exp (-L^2) := hJp
      _ ≤ 5/(n : ℝ)^3 := by
        rw [show L^2 = power from Real.sq_sqrt (by positivity)]
        exact (add_le_add hP₃ (mul_le_mul_of_nonneg_left hExp (by norm_num))).trans_eq (by ring)
      _ ≤ 1/(n : ℝ) := by
        rw [show (1/(n : ℝ)) = (n : ℝ)^2/(n : ℝ)^3 by field_simp [hN₀.ne']]
        exact div_le_div_of_nonneg_right (by nlinarith only [hn₅,sq_nonneg ((n : ℝ)-5)]) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (mul_pos hN₀ ha)
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha₁ hN₀.le)
  have hMean : a+t*c/2 ≤ ‖∫ w, deformedShiftSchurDenominator w i z.re z.im ∂gaussianFrom u t‖ :=
    abs_height_add_half_densityTime_le_norm_of_deformedShift_reference_close u i ht.le hz hD₀.1
      ((norm_integral_deformedShiftSchurDenominator_sub_freeStieltjes_le u hu i ht.le hz hK hG hLocZ).trans
        ((mul_le_mul_of_nonneg_left hMeanSmall ht.le).trans_eq (by ring)))
  exact integral_norm_sq_centered_deformedShift_deletionTrace_le_ward_of_radius u hu i ht hz hK hA₀.le hG hJ
    hNη hKsq hP hPH hD₀.2 hR (min_le_left _ _) hRSize hLoc hκ hS.le (le_add_of_nonneg_right (div_nonneg (mul_nonneg ht.le hc.le) (by norm_num)))
    (by unfold κ; nlinarith only [ha])
    hSt₀ hMean hFloor

/-- Under the original deterministic-start assumptions, (6.69) holds in
square mean on the two inner spectral windows where the true local-law
half-height circles remain inside the native rectangle. -/
theorem eventually_deformedShift_native_deletionTrace_ward
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let H := 1/(16*A^2)
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ z : ℂ, z.re ∈ Icc (E₀-r/4) (E₀+r/4) →
        2*(n : ℝ)^(4*δ-1) ≤ |z.im| → |z.im| ≤ r/2 → |z.im| ≤ H/2 →
        ∀ i : Fin n,
          let μ := gaussianFrom u t
          let D (w : UpperEntries n) := (n : ℂ)*
            (traceResolvent w z.re z.im-normalizedMinorResolventTrace w i z.re z.im)
          (∫ w, ‖D w-(∫ v, D v ∂μ)‖^2 ∂μ) ≤ C/((n : ℝ)*|z.im|^3) := by
  intro H
  obtain ⟨C,hC,h⟩ := eventually_deformedShift_native_deletionTrace_ward_of_window hδ hδ₄ hA
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n h
  intro u E₀ r η₀ t hr hr₁ hη₀ hWindow hReg ht₁ ht₂ hu z hzE hzLow hzR hzH i
  exact h u E₀ r η₀ t hr hr₁ hη₀ hWindow hReg ht₁ ht₂ hu z hzE hzLow (Or.inl hzR) hzH i

end LevyProbe
