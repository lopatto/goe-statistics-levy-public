module

public import Gaussian.WeakDiagonalCorridor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform finite Gaussian stability on the full native rectangle. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace LevyProbe

private theorem characteristicMass_le_time_div_height_sq {J : Type*} [Fintype J] [Nonempty J]
    (d : J → ℝ) {s : ℝ} (hs : 0 ≤ s) {w : ℂ} (hw : 0 < w.im) :
    characteristicMass d s w ≤ s/w.im^2 := by
  let N := (Fintype.card J : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hT (j : J) : Complex.normSq (inversePole d w j) ≤ (w.im⁻¹)^2 := by
    rw [← Complex.sq_norm]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    unfold inversePole
    rw [norm_inv]
    apply inv_anti₀ hw
    have h := Complex.abs_im_le_norm ((d j : ℂ)-w)
    rwa [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hw] at h
  unfold characteristicMass
  calc
    _ ≤ (s/N)*(∑ _ : J, (w.im⁻¹)^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hT j) (div_nonneg hs hN.le)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_pow]
      change (s/N)*(N*(w.im^2)⁻¹) = _
      rw [← mul_assoc,div_mul_cancel₀ _ hN.ne',div_eq_mul_inv]

/-- At a fixed high height the subordination map is contractive and the
real part of its characteristic slope is bounded from below directly. -/
theorem re_characteristicSlope_lower_of_time {J : Type*} [Fintype J] [Nonempty J]
    (d : J → ℝ) {s : ℝ} (hs : 0 ≤ s) {w : ℂ} (hw : 0 < w.im)
    (hTime : s ≤ w.im^2/2) :
    1/2 ≤ (characteristicSlope d s w).re := by
  have hMass := characteristicMass_le_time_div_height_sq d hs hw
  have hFrac : s/w.im^2 ≤ 1/2 := (div_le_iff₀ (sq_pos_of_pos hw)).2 (by linarith only [hTime])
  rw [re_characteristicSlope_eq]
  have hTail : 0 ≤
      (2*s*w.im^2/(Fintype.card J : ℝ))*∑ j, (Complex.normSq (inversePole d w j))^2 := by positivity
  linarith only [hTail,hMass,hFrac]

/-- The normalized BHY characteristic has a stable slope throughout its native
rectangle, with a common lower bound at low and high heights. -/
theorem eventually_diagonalCharacteristic_regular_native {δ κ A : ℝ}
    (hδ : 0 < δ) (hκ : 0 < κ) (hκ₁ : κ < 1) (hA : 1 < A) :
    let c := 1/A
    let b := min 1 (c/(A*(1+(4*A^2)^2)))
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
    ∀ (u : UpperEntries n) (E₀ r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt u E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      0 < s ∧ s ≤ (1-κ)^2/2 ∧
      ∀ E η, InRectangle (Icc (E₀-(1-κ)*r) (E₀+(1-κ)*r)) 0 (1-κ*r) E η →
        let d := fun i => symmetricFill u i i
        let w := subordinatePoint u s E η
        c ≤ (freeStieltjes u s E η).im ∧ (freeStieltjes u s E η).im ≤ A ∧
        characteristicMass d s w ≤ 1 ∧ b ≤ (characteristicSlope d s w).re := by
  intro c b
  let H := 1/(16*A^2)
  have hApos : 0 < A := zero_lt_one.trans hA
  have hH : 0 < H := by unfold H; positivity
  have hT : 0 < min (H/A) (min (H^2/2) ((1-κ)^2/2)) := by
    exact lt_min (div_pos hH hApos)
      (lt_min (by positivity) (by have := sub_pos.mpr hκ₁; positivity))
  have hAt : Tendsto (fun n : ℕ => Real.rpow n (-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨nSmall,hnSmall⟩ := eventually_atTop.mp (hAt.eventually (Iio_mem_nhds hT))
  obtain ⟨_K,_,nReg,hnReg⟩ := deterministicGaussianLaw_with_characteristicInput δ κ A hδ hκ hκ₁ hA
  refine ⟨max nSmall nReg,?_⟩
  intro n hn hn₀ u E₀ r η₀ s hr hr₁ hη hscale hreg hs₀ hs₁ hDiag
  let _ : Nonempty (Fin n) := ⟨⟨0,hn₀⟩⟩
  have hnS := hnSmall n ((le_max_left _ _).trans hn)
  have hnR := (le_max_right nSmall nReg).trans hn
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hηpos : 0 < η₀ := (Real.rpow_pos_of_pos hN _).trans_le hη
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN _) hηpos).trans_le hs₀
  have hssmall : s ≤ min (H/A) (min (H^2/2) ((1-κ)^2/2)) := by
    refine hs₁.trans ?_
    have h := mul_le_mul_of_nonneg_left hr₁ (Real.rpow_nonneg hN.le (-δ))
    rw [mul_one] at h
    exact h.trans hnS.le
  have hssmall' := hssmall.trans (min_le_right _ _)
  refine ⟨hs,hssmall'.trans (min_le_right _ _),?_⟩
  intro E η hOut
  let w := subordinatePoint u s E η
  let d := fun i => symmetricFill u i i
  have hMem := (hnReg n hnR hn₀ u E₀ r η₀ s hr hr₁ hη hscale hreg hs₀ hs₁ E η hOut).1
  obtain ⟨hw,hFix⟩ := stieltjesVector_diagonal_subordinatePoint hn₀ u hDiag (E := E) hs.le hOut.2.1
  have hIm := hreg.2.2 w.re w.im ⟨hMem.1,hw,hMem.2.1,hMem.2.2⟩
  rw [traceResolvent_eq_diagonalStieltjesVector u hDiag (show 0 < w.im from hw),hFix] at hIm
  by_cases hηH : η ≤ H
  · have hwIm : w.im ≤ 2*H := by
      have hsa := (le_div_iff₀ hApos).mp (hssmall.trans (min_le_left _ _))
      have hProd := mul_le_mul_of_nonneg_left hIm.2 hs.le
      change (subordinatePoint u s E η).im ≤ _
      rw [subordinatePoint_im]
      linarith only [hProd,hsa,hηH]
    have hHeight : 4*A^2*w.im ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hwIm (by positivity)).trans ?_
      unfold H
      field_simp [hApos.ne']
      nlinarith only [sq_nonneg A]
    exact diagonalCharacteristic_regular_slope hn₀ u hDiag hs hOut.2.1 hA hreg hMem hHeight
  · have hChar : characteristic d s w = (E : ℂ)+(η : ℂ)*Complex.I := by
      unfold characteristic
      rw [hFix]
      unfold w subordinatePoint
      ring
    have hMass := (mem_closedCharacteristicDomain_of_upper hs hw
      (by rw [hChar]; simpa [Complex.mul_im] using hOut.2.1)).2
    have hHeight : H ≤ w.im := by
      change H ≤ (subordinatePoint u s E η).im
      rw [subordinatePoint_im]
      have h := mul_nonneg hs.le ((div_pos one_pos hApos).trans hIm.1).le
      linarith only [le_of_not_ge hηH,h]
    have hTime : s ≤ w.im^2/2 := by
      have h := pow_le_pow_left₀ hH.le hHeight 2
      exact (hssmall'.trans (min_le_left _ _)).trans (by linarith only [h])
    have hb : b ≤ 1/2 := by
      unfold b c
      refine (min_le_right _ _).trans ?_
      have hA₁ : 1 ≤ A := hA.le
      have hA₂ : 1 ≤ A^2 := one_le_pow₀ hA₁
      have h4 : 1 ≤ (4*A^2)^2 := one_le_pow₀ (by linarith only [hA₂])
      have hD : 2 ≤ A*(1+(4*A^2)^2) := by
        have h := mul_le_mul hA₁ (show 2 ≤ 1+(4*A^2)^2 by linarith only [h4])
          (by norm_num) hApos.le
        simpa only [one_mul] using h
      have hInv := one_div_le_one_div_of_le one_pos hA₁
      exact (div_le_iff₀ (by positivity)).2 (by linarith only [hD,hInv])
    exact ⟨hIm.1.le,hIm.2,hMass,hb.trans (re_characteristicSlope_lower_of_time d hs.le hw hTime)⟩

end LevyProbe
