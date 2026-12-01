module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic

/-! Replacing ensemble averages in the two signed Wick coefficients
uses relative errors without a second copy of the outer Ward weight. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- A relative denominator difference controls one reciprocal and
its square against the actual inverse denominator. -/
theorem norm_inv_and_inv_sq_sub_le_of_reference_floor
    {a b : ℂ} {L e : ℝ} (hL : 0 < L) (he : 0 ≤ e)
    (ha : a ≠ 0) (hb : L ≤ ‖b‖) (hClose : ‖a-b‖ ≤ e*L) :
    ‖a⁻¹-b⁻¹‖ ≤ e*‖a⁻¹‖ ∧
      ‖(a⁻¹)^2-(b⁻¹)^2‖ ≤ (2+e)*e*‖a⁻¹‖^2 ∧
      ‖b⁻¹‖ ≤ (1+e)*‖a⁻¹‖ := by
  have hb' : b ≠ 0 := norm_pos_iff.mp (hL.trans_le hb)
  have hInv : ‖a⁻¹-b⁻¹‖ ≤ e*‖a⁻¹‖ := by
    rw [show a⁻¹-b⁻¹ = (b-a)/b*a⁻¹ by field_simp [ha,hb'] <;> ring,
      norm_mul,norm_div,norm_sub_rev b a]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    apply (div_le_iff₀ (hL.trans_le hb)).2
    exact hClose.trans (mul_le_mul_of_nonneg_left hb he)
  have hB : ‖b⁻¹‖ ≤ (1+e)*‖a⁻¹‖ := by
    rw [show b⁻¹ = a⁻¹-(a⁻¹-b⁻¹) by ring]
    exact ((norm_sub_le _ _).trans (add_le_add le_rfl hInv)).trans_eq (by ring)
  refine ⟨hInv,?_,hB⟩
  rw [show (a⁻¹)^2-(b⁻¹)^2 = (a⁻¹-b⁻¹)*(a⁻¹+b⁻¹) by ring,norm_mul]
  exact (mul_le_mul hInv ((norm_add_le _ _).trans (add_le_add le_rfl hB))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The combined expected-to-free Wick coefficient difference retains
one common outer Ward weight and exposes each physical error scale. -/
theorem norm_deformedShift_T2_wickCoefficient_sub_le
    {O O₀ a a₀ r r₀ P P₀ H D : ℂ} {W L B E₀ E₁ E₂ E₃ : ℝ}
    (hL : 0 < L) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hE₃ : 0 ≤ E₃)
    (hO : ‖O‖ ≤ W) (hO₀ : ‖O₀‖ ≤ W) (hOdiff : ‖O-O₀‖ ≤ E₀*W)
    (ha : ‖a‖ ≤ 1/L) (ha₀ : ‖a₀‖ ≤ 1/L) (had : ‖a-a₀‖ ≤ E₁/L)
    (hR₀ : ‖r₀‖ ≤ B) (hRd : ‖r-r₀‖ ≤ E₂)
    (hP : ‖P‖ ≤ 1) (hPd : ‖P-P₀‖ ≤ E₃) :
    ‖O*(a*H+a^2*r*D)*P-O₀*(a₀*H+a₀^2*r₀*D)*P₀‖ ≤
      W*((E₀+E₁+E₃)*‖H‖/L+((E₀+2*E₁+E₃)*B+E₂)*‖D‖/L^2) := by
  let I := a*H+a^2*r*D
  let I₀ := a₀*H+a₀^2*r₀*D
  have hA₂ : ‖a^2-a₀^2‖ ≤ 2*E₁/L^2 := by
    rw [show a^2-a₀^2 = (a-a₀)*(a+a₀) by ring,norm_mul]
    exact (mul_le_mul had ((norm_add_le _ _).trans (add_le_add ha ha₀)) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hA₀₂ := pow_le_pow_left₀ (norm_nonneg _) ha₀ 2
  have hA₁₂ := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hI₀ : ‖I₀‖ ≤ ‖H‖/L+B*‖D‖/L^2 := by
    have hA₀H : ‖a₀*H‖ ≤ (1/L)*‖H‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ha₀ (norm_nonneg _)
    have hB₀D : ‖a₀^2*r₀*D‖ ≤ (1/L)^2*B*‖D‖ := by
      rw [norm_mul,norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hA₀₂ hR₀ (norm_nonneg _) (by positivity)) (norm_nonneg _)
    unfold I₀
    exact ((norm_add_le _ _).trans (add_le_add hA₀H hB₀D)).trans_eq (by ring)
  have hId : ‖I-I₀‖ ≤ E₁*‖H‖/L+(2*E₁*B+E₂)*‖D‖/L^2 := by
    have hA₁H : ‖(a-a₀)*H‖ ≤ (E₁/L)*‖H‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right had (norm_nonneg _)
    have hN₁ : ‖a^2*(r-r₀)‖ ≤ (1/L)^2*E₂ := by
      rw [norm_mul,norm_pow]
      exact mul_le_mul hA₁₂ hRd (norm_nonneg _) (by positivity)
    have hN₂ : ‖(a^2-a₀^2)*r₀‖ ≤ (2*E₁/L^2)*B := by
      rw [norm_mul]
      exact mul_le_mul hA₂ hR₀ (norm_nonneg _) (by positivity)
    have hD₁ : ‖(a^2*(r-r₀)+(a^2-a₀^2)*r₀)*D‖ ≤
        ((1/L)^2*E₂+(2*E₁/L^2)*B)*‖D‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hN₁ hN₂)) (norm_nonneg _)
    rw [show I-I₀ = (a-a₀)*H+(a^2*(r-r₀)+(a^2-a₀^2)*r₀)*D by unfold I I₀; ring]
    exact ((norm_add_le _ _).trans (add_le_add hA₁H hD₁)).trans_eq (by ring)
  change ‖O*I*P-O₀*I₀*P₀‖ ≤ _
  rw [show O*I*P-O₀*I₀*P₀ = O*(I-I₀)*P+(O-O₀)*I₀*P+O₀*I₀*(P-P₀) by ring]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ W*(E₁*‖H‖/L+(2*E₁*B+E₂)*‖D‖/L^2)*1+
        (E₀*W)*(‖H‖/L+B*‖D‖/L^2)*1+W*(‖H‖/L+B*‖D‖/L^2)*E₃ := by
      exact add_le_add (add_le_add
        (mul_le_mul (mul_le_mul hO hId (norm_nonneg _) hW) hP (norm_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul hOdiff hI₀ (norm_nonneg _) (by positivity)) hP (norm_nonneg _) (by positivity)))
        (mul_le_mul (mul_le_mul hO₀ hI₀ (norm_nonneg _) hW) hPd (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- The outer coefficient `a⁻² / (1 - Q)` and its free reference have one
common actual reciprocal-square majorant. -/
theorem norm_deformedShift_T2_outerCoefficients_le
    {a a₀ Q Q₀ : ℂ} {L b e : ℝ}
    (hL : 0 < L) (hb : 0 < b) (he : 0 ≤ e) (he₁ : e ≤ 1)
    (ha : a ≠ 0) (ha₀ : L ≤ ‖a₀‖) (hA : ‖a-a₀‖ ≤ e*L)
    (hQ : b/2 ≤ ‖1-Q‖) (hQ₀ : b ≤ ‖1-Q₀‖)
    (hDiff : ‖Q-Q₀‖ ≤ 6*e) :
    let O := (a⁻¹)^2/(1-Q)
    let O₀ := (a₀⁻¹)^2/(1-Q₀)
    let W := (4/b)*‖a⁻¹‖^2
    ‖O‖ ≤ W ∧ ‖O₀‖ ≤ W ∧ ‖O-O₀‖ ≤ ((2+12/b)*e)*W := by
  intro O O₀ W
  let x := a⁻¹
  let y := a₀⁻¹
  let u := 1-Q
  let v := 1-Q₀
  obtain ⟨hDif,hSq,hInv⟩ := norm_inv_and_inv_sq_sub_le_of_reference_floor hL he ha ha₀ hA
  have hY : ‖y‖ ≤ 2*‖x‖ :=
    hInv.trans (mul_le_mul_of_nonneg_right (by linarith only [he₁] : 1+e ≤ 2) (norm_nonneg _))
  have hY₂ : ‖y‖^2 ≤ 4*‖x‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hY 2).trans_eq (by ring)
  have hR : ‖x^2-y^2‖ ≤ 3*e*‖x‖^2 :=
    hSq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [he₁] : 2+e ≤ 3) he) (sq_nonneg _))
  have hU : ‖u⁻¹‖ ≤ 2/b := by
    rw [norm_inv]
    exact (inv_anti₀ (half_pos hb) hQ).trans_eq (by ring)
  have hV : ‖v⁻¹‖ ≤ 1/b := by
    rw [norm_inv,one_div]
    exact inv_anti₀ hb hQ₀
  have hu : u ≠ 0 := norm_pos_iff.mp ((half_pos hb).trans_le hQ)
  have hv : ‖u-v‖ ≤ (6*e/b)*b := by
    rw [show u-v = -(Q-Q₀) by unfold u v; ring, norm_neg,div_mul_cancel₀ _ hb.ne']
    exact hDiff
  have hQd : ‖u⁻¹-v⁻¹‖ ≤ 12*e/b^2 := by
    exact ((norm_inv_and_inv_sq_sub_le_of_reference_floor hb (by positivity) hu hQ₀ hv).1.trans
      (mul_le_mul_of_nonneg_left hU (by positivity))).trans_eq (by ring)
  have hOeq : O = x^2*u⁻¹ := rfl
  have hO₀eq : O₀ = y^2*v⁻¹ := rfl
  rw [hOeq,hO₀eq]
  refine ⟨?_,?_,?_⟩
  · rw [norm_mul,norm_pow]
    have hU' : ‖u⁻¹‖ ≤ 4/b :=
      hU.trans (div_le_div_of_nonneg_right (by norm_num) hb.le)
    exact (mul_le_mul_of_nonneg_left hU' (sq_nonneg ‖x‖)).trans_eq (by unfold W x; ring)
  · rw [norm_mul,norm_pow]
    exact (mul_le_mul hY₂ hV (norm_nonneg _) (by positivity)).trans_eq (by unfold W; ring)
  · rw [show x^2*u⁻¹-y^2*v⁻¹ = (x^2-y^2)*u⁻¹+y^2*(u⁻¹-v⁻¹) by ring]
    have hTerm₁ : ‖(x^2-y^2)*u⁻¹‖ ≤ (3*e*‖x‖^2)*(2/b) := by
      rw [norm_mul]
      exact mul_le_mul hR hU (norm_nonneg _) (by positivity)
    have hTerm₂ : ‖y^2*(u⁻¹-v⁻¹)‖ ≤ (4*‖x‖^2)*(12*e/b^2) := by
      rw [norm_mul,norm_pow]
      exact mul_le_mul hY₂ hQd (norm_nonneg _) (by positivity)
    refine ((norm_add_le _ _).trans (add_le_add hTerm₁ hTerm₂)).trans ?_
    have hAdd : (3*e*‖x‖^2)*(2/b)+(4*‖x‖^2)*(12*e/b^2) ≤
        (8*e*‖x‖^2)/b+(4*‖x‖^2)*(12*e/b^2) := by
      refine add_le_add ?_ le_rfl
      rw [show (3*e*‖x‖^2)*(2/b) = (6*e*‖x‖^2)/b by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (6:ℝ) ≤ 8) he)
          (sq_nonneg _)) hb.le
    exact hAdd.trans_eq (by unfold W x; ring)

end LevyProbe
