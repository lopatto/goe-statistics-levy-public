module

public import Gaussian.ShortRangeNativeVarianceClock

/-! The original near, intermediate and exterior powers give a microscopic endpoint error. -/

@[expose] public section

noncomputable section

open Filter

namespace LevyProbe

/-- Independent entry gain and near-window exponents leave a power after
summing near columns. The medium tail and arbitrarily strong far tail
then give a common microscopic power for the full α-averaged error. -/
theorem exists_eventually_shortRange_alphaEndpoint_error_power
    {A ξ ω₁ εcut εentry tailPower omitGain slackGain τ₁ : ℝ}
    (hNearGap : ξ < εcut) (hEntryGap : εcut+ξ < εentry) (hTailGap : A+3 < tailPower)
    (hOmitGain : 0 < omitGain) (hSlackGain : 0 < slackGain) (hτ₁ : 0 < τ₁)
    {Ccount Centry Cmid Cfar Csmall Crough Cforce Comission : ℝ}
    (hCount : 0 ≤ Ccount) (hEntry : 0 ≤ Centry) (hMid : 0 ≤ Cmid) (hFar : 0 ≤ Cfar)
    (hSmall : 0 ≤ Csmall) (hRough : 0 ≤ Crough) (hForce : 0 ≤ Cforce) (hOmission : 0 ≤ Comission) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      ∀ T t₁ count entry mid far small rough force omission : ℝ,
      0 ≤ T → T ≤ 1 → τ₁*N^ω₁ ≤ N*t₁ →
      0 ≤ count → 0 ≤ entry → 0 ≤ mid → 0 ≤ far → 0 ≤ small → 0 ≤ rough → 0 ≤ force →
      count ≤ Ccount*N^(ω₁+εcut) → entry ≤ Centry*N^(-εentry)/(N*t₁) →
      mid ≤ Cmid*N^(-εcut) → far ≤ Cfar*N^(-tailPower) →
      small ≤ Csmall*N^ξ/N → rough ≤ Crough*N^A → force ≤ Cforce*N^(A+2) →
      T*omission ≤ Comission*N^(-1-omitGain) →
      2*T*omission+T*(far*force)+(count*entry*small+mid*small+far*rough)+N^(-1-slackGain) ≤
        N^(-1-c) := by
  let m := min (εcut-ξ) (min (εentry-(εcut+ξ)) (min (tailPower-(A+3)) (min omitGain slackGain)))
  let c := m/2
  let E := (Ccount*(Centry/τ₁))*Csmall
  let C := 2*Comission+Cfar*Cforce+(E+Cmid*Csmall+Cfar*Crough)+1
  have hm : 0 < m := lt_min (sub_pos.mpr hNearGap) (lt_min (sub_pos.mpr hEntryGap)
    (lt_min (sub_pos.mpr hTailGap) (lt_min hOmitGain hSlackGain)))
  have hc : 0 < c := half_pos hm
  have hmn : m ≤ εcut-ξ := min_le_left _ _
  have hme : m ≤ εentry-(εcut+ξ) := (min_le_right _ _).trans (min_le_left _ _)
  have hmf : m ≤ tailPower-(A+3) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmo : m ≤ omitGain := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hms : m ≤ slackGain := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_shortRangeConstant_le_nat_rpow C hc] with n hn hConst
  intro N T t₁ count entry mid far small rough force omission hT hT₁ hClock
    hCount₀ hEntry₀ hMid₀ hFar₀ hSmall₀ hRough₀ hForce₀ hc' he' hm' hf' hs' hr' hforce' ho'
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hPow (x : ℝ) : 0 ≤ N^x := Real.rpow_nonneg hN.le x
  have hRoot : 0 < τ₁*N^ω₁ := mul_pos hτ₁ (Real.rpow_pos_of_pos hN _)
  have hEntry' : entry ≤ (Centry/τ₁)*N^(-εentry-ω₁) := he'.trans (by
    calc
      _ ≤ (Centry*N^(-εentry))/(τ₁*N^ω₁) :=
        div_le_div_of_nonneg_left (mul_nonneg hEntry (hPow _)) hRoot hClock
      _ = (Centry/τ₁)*(N^(-εentry)/N^ω₁) := by field_simp
      _ = _ := by rw [← Real.rpow_sub hN])
  have hSmall' : small ≤ Csmall*N^(ξ-1) := hs'.trans_eq (by
    rw [Real.rpow_sub hN,Real.rpow_one,← mul_div_assoc])
  have hNearPart : count*entry*small ≤ E*N^(-1-m) := by
    calc
      _ ≤ (Ccount*N^(ω₁+εcut))*((Centry/τ₁)*N^(-εentry-ω₁))*(Csmall*N^(ξ-1)) :=
        mul_le_mul (mul_le_mul hc' hEntry' hEntry₀ (mul_nonneg hCount (hPow _))) hSmall' hSmall₀
          (mul_nonneg (mul_nonneg hCount (hPow _)) (mul_nonneg (div_nonneg hEntry hτ₁.le) (hPow _)))
      _ = E*N^(εcut+ξ-εentry-1) := by
        unfold E
        calc
          _ = (Ccount*(Centry/τ₁))*Csmall*(N^(ω₁+εcut)*N^(-εentry-ω₁)*N^(ξ-1)) := by ring
          _ = _ := by rw [← Real.rpow_add hN,← Real.rpow_add hN]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hme]))
        (by unfold E; positivity)
  have hMidPart : mid*small ≤ (Cmid*Csmall)*N^(-1-m) := by
    calc
      _ ≤ (Cmid*N^(-εcut))*(Csmall*N^(ξ-1)) :=
        mul_le_mul hm' hSmall' hSmall₀ (mul_nonneg hMid (hPow _))
      _ = (Cmid*Csmall)*N^(ξ-εcut-1) := by
        calc
          _ = (Cmid*Csmall)*(N^(-εcut)*N^(ξ-1)) := by ring
          _ = _ := by rw [← Real.rpow_add hN]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hmn]))
        (mul_nonneg hMid hSmall)
  have hFarPart : far*rough ≤ (Cfar*Crough)*N^(-1-m) := by
    calc
      _ ≤ (Cfar*N^(-tailPower))*(Crough*N^A) :=
        mul_le_mul hf' hr' hRough₀ (mul_nonneg hFar (hPow _))
      _ = (Cfar*Crough)*N^(-tailPower+A) := by rw [Real.rpow_add hN]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hmf]))
        (mul_nonneg hFar hRough)
  have hForcePart : T*(far*force) ≤ (Cfar*Cforce)*N^(-1-m) := by
    calc
      _ ≤ far*force := mul_le_of_le_one_left (mul_nonneg hFar₀ hForce₀) hT₁
      _ ≤ (Cfar*N^(-tailPower))*(Cforce*N^(A+2)) :=
        mul_le_mul hf' hforce' hForce₀ (mul_nonneg hFar (hPow _))
      _ = (Cfar*Cforce)*N^(-tailPower+(A+2)) := by rw [Real.rpow_add hN (-tailPower) (A+2)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hmf]))
        (mul_nonneg hFar hForce)
  have hOmitPart : T*omission ≤ Comission*N^(-1-m) := ho'.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hmo])) hOmission)
  have hSlackPart : N^(-1-slackGain) ≤ N^(-1-m) := Real.rpow_le_rpow_of_exponent_le hN₁
    (by linarith only [hms])
  have hAll : 2*T*omission+T*(far*force)+(count*entry*small+mid*small+far*rough)+N^(-1-slackGain) ≤
      C*N^(-1-m) := by
    unfold C
    linarith only [hOmitPart,hForcePart,hNearPart,hMidPart,hFarPart,hSlackPart]
  exact hAll.trans ((mul_le_mul_of_nonneg_right hConst (hPow _)).trans_eq (by
    rw [← Real.rpow_add hN]
    congr 1
    unfold c
    ring))

end LevyProbe
