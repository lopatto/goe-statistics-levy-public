module

public import Gaussian.ShiftCenteredSecondMoment
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Replacing a Schur response by a deterministic ratio on a good event. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- For the exact Schur deletion ratio, a good-event denominator floor
converts the two entry moments into one centered ratio moment. A global
rank bound controls its exceptional contribution. -/
theorem integral_norm_sq_centered_schurRatio_le_of_good
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → ℂ} (hA : Measurable A) (hB : Measurable B) (a b : ℂ)
    {L C P : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (ha : L ≤ ‖a‖) (hb : ‖1+b‖ ≤ C) {G : Set Ω} (hG : MeasurableSet G)
    (hFloor : ∀ w ∈ G, L ≤ ‖A w‖) (hRank : ∀ w, ‖(1+B w)/A w‖ ≤ P)
    (hAi : Integrable (fun w => ‖A w-a‖^2) μ)
    (hBi : Integrable (fun w => ‖B w-b‖^2) μ) :
    let D (w : Ω) := (1+B w)/A w
    (∫ w, ‖D w-(∫ v, D v ∂μ)‖^2 ∂μ) ≤
      (2/L^2)*(∫ w, ‖B w-b‖^2 ∂μ)+
      (2*C^2/L^4)*(∫ w, ‖A w-a‖^2 ∂μ)+(P+C/L)^2*μ.real Gᶜ := by
  intro D
  let q := (1+b)/a
  let U (w : Ω) := 2/L^2*‖B w-b‖^2
  let V (w : Ω) := 2*C^2/L^4*‖A w-a‖^2
  let W := Gᶜ.indicator (fun _ : Ω => (P+C/L)^2)
  have hq : ‖q‖ ≤ C/L := by
    simp only [q,norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hL ha |>.trans
      (div_le_div_of_nonneg_right hb hL.le)
  have hD : Measurable D := (measurable_const.add hB).div hA
  have hD₂ : MemLp D 2 μ := (memLp_const P).of_le hD.aestronglyMeasurable (ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg hP]
    exact hRank w)
  refine (integral_norm_sq_sub_mean_le_sub_const hD₂ q).trans ?_
  have hPt (w : Ω) : ‖D w-q‖^2 ≤ U w+V w+W w := by
    by_cases hw : w ∈ G
    · have hA₀ := hFloor w hw
      have haN : a ≠ 0 := norm_pos_iff.mp (hL.trans_le ha)
      have hAN : A w ≠ 0 := norm_pos_iff.mp (hL.trans_le hA₀)
      have hInv : ‖(A w)⁻¹-a⁻¹‖ ≤ ‖A w-a‖/L^2 := by
        rw [inv_sub_inv hAN haN,norm_div,norm_mul,norm_sub_rev a (A w)]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hL) (by
          rw [pow_two]
          exact mul_le_mul hA₀ ha hL.le (hL.trans_le hA₀).le)
      have hId : D w-q = (B w-b)/A w+(1+b)*((A w)⁻¹-a⁻¹) := by
        simp only [D,q,div_eq_mul_inv]
        ring
      have hNorm : ‖D w-q‖ ≤ ‖B w-b‖/L+C*(‖A w-a‖/L^2) := by
        rw [hId]
        refine (norm_add_le _ _).trans ?_
        rw [norm_div,norm_mul]
        exact add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) hL hA₀)
          (mul_le_mul hb hInv (norm_nonneg _) hC)
      have hS := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
      have h₂ : U w=2*(‖B w-b‖/L)^2 := by unfold U; ring
      have h₄ : V w=2*(C*(‖A w-a‖/L^2))^2 := by unfold V; ring
      have hW : W w = 0 := indicator_of_notMem (show w ∉ Gᶜ from fun h => h hw) _
      rw [hW,add_zero,h₂,h₄]
      exact hS.trans (by nlinarith only [sq_nonneg (‖B w-b‖/L-C*(‖A w-a‖/L^2))])
    · have hNorm := (norm_sub_le (D w) q).trans (add_le_add (hRank w) hq)
      have hW : W w=(P+C/L)^2 := indicator_of_mem (show w ∈ Gᶜ from hw) _
      rw [hW]
      exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans
        (le_add_of_nonneg_left (by unfold U V; positivity))
  have hU : Integrable U μ := hBi.const_mul _
  have hV : Integrable V μ := hAi.const_mul _
  have hW : Integrable W μ := (integrable_const _).indicator hG.compl
  have hM : Integrable (fun w => ‖D w-q‖^2) μ :=
    (hD₂.sub (memLp_const q)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  refine (integral_mono hM ((hU.add hV).add hW) hPt).trans_eq ?_
  rw [integral_add' (hU.add hV) hW,integral_add' hU hV]
  simp only [U,V,W,integral_const_mul,integral_indicator hG.compl,setIntegral_const,smul_eq_mul]
  ring

end LevyProbe
