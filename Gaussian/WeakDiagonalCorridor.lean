module

public import Gaussian.DiagonalCharacteristic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform characteristic stability on a fixed small-height corridor. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- Uniform characteristics for the normalized `mestimategijestimate` setup.
The height bound depends only on the fixed regularity constant. -/
theorem eventually_diagonalCharacteristic_regular_corridor {δ A : ℝ}
    (hδ : 0 < δ) (hA : 1 < A) :
    let H := 1/(16*A^2)
    let c := 1/A
    let b := min 1 (c/(A*(1+(4*A^2)^2)))
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
    ∀ (u : UpperEntries n) (E₀ r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt u E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      0 < s ∧ s ≤ H^2/2 ∧
      ∀ E η, InRectangle (Icc (E₀-r/2) (E₀+r/2)) 0 H E η →
        let d := fun i => symmetricFill u i i
        let w := subordinatePoint u s E η
        c ≤ (freeStieltjes u s E η).im ∧ (freeStieltjes u s E η).im ≤ A ∧
        characteristicMass d s w ≤ 1 ∧ b ≤ (characteristicSlope d s w).re := by
  intro H c b
  have hApos : 0 < A := zero_lt_one.trans hA
  have hH : 0 < H := by unfold H; positivity
  have hHhalf : H ≤ 1/2 := by
    unfold H
    apply (div_le_iff₀ (by positivity : 0 < 16*A^2)).2
    nlinarith only [hA,sq_nonneg (A-1)]
  have hS : 0 < min (H/A) (H^2/2) := lt_min (div_pos hH hApos) (by positivity)
  have hAt : Tendsto (fun n : ℕ => Real.rpow n (-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨nSmall,hnSmall⟩ := eventually_atTop.mp (hAt.eventually (Iio_mem_nhds hS))
  obtain ⟨_K,_,nReg,hnReg⟩ :=
    deterministicGaussianLaw_with_characteristicInput δ (1/2) A hδ (by norm_num) (by norm_num) hA
  refine ⟨max nSmall nReg,?_⟩
  intro n hn hn₀ u E₀ r η₀ s hr hr₁ hη hscale hreg hs₀ hs₁ hDiag
  have hnS := hnSmall n ((le_max_left _ _).trans hn)
  have hnR := (le_max_right nSmall nReg).trans hn
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hηpos : 0 < η₀ := (Real.rpow_pos_of_pos hN _).trans_le hη
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN _) hηpos).trans_le hs₀
  have hssmall : s ≤ min (H/A) (H^2/2) := by
    refine hs₁.trans ?_
    have h := mul_le_mul_of_nonneg_left hr₁ (Real.rpow_nonneg hN.le (-δ))
    rw [mul_one] at h
    exact h.trans hnS.le
  refine ⟨hs,hssmall.trans (min_le_right _ _),?_⟩
  intro E η hOut
  let w := subordinatePoint u s E η
  have hOut' : InRectangle (Icc (E₀-(1-1/2)*r) (E₀+(1-1/2)*r)) 0 (1-(1/2)*r) E η := by
    refine ⟨?_,hOut.2.1,hOut.2.2.1,hOut.2.2.2.trans (hHhalf.trans ?_)⟩
    · simpa only [show (1-1/2 : ℝ)*r = r/2 by ring] using hOut.1
    · linarith only [hr₁]
  have hMem := (hnReg n hnR hn₀ u E₀ r η₀ s hr hr₁ hη hscale hreg hs₀ hs₁ E η hOut').1
  have hw : 0 < w.im := hηpos.trans_le hMem.2.1
  have hIm := hreg.2.2 w.re w.im ⟨hMem.1,hw,hMem.2.1,hMem.2.2⟩
  have hwIm : w.im ≤ 2*H := by
    have hFix := (freeStieltjes_isSubordination hn₀ u (E := E) hs.le hOut.2.1).2
    rw [← subordinatePoint_re u s E η,← subordinatePoint_im u s E η] at hFix
    rw [← hFix] at hIm
    have hsa := (le_div_iff₀ hApos).mp (hssmall.trans (min_le_left _ _))
    have hProd := mul_le_mul_of_nonneg_left hIm.2 hs.le
    change (subordinatePoint u s E η).im ≤ _
    rw [subordinatePoint_im]
    linarith only [hProd,hsa,hOut.2.2.2]
  have hHeight : 4*A^2*w.im ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hwIm (by positivity)).trans ?_
    unfold H
    field_simp [hApos.ne']
    nlinarith only [sq_nonneg A]
  exact diagonalCharacteristic_regular_slope hn₀ u hDiag hs hOut.2.1 hA hreg hMem hHeight

end LevyProbe
