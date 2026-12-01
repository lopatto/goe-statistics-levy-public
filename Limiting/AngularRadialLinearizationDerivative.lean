module

public import Limiting.AngularRadialLinearizationValue
public import Limiting.AngularSmoothRadial
import Limiting.AngularParameterBounds

/-! Weighted derivative control for the nonlinear radial remainder at the zero-height seed. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate Real

namespace LevyProbe

private theorem norm_linearRateDiff_le (h : ℂ) : ‖h-conj h‖ ≤ 2*‖h‖ := by
  exact (norm_sub_le _ _).trans_eq (by rw [Complex.norm_conj,two_mul])

/-- The radial value estimate in normalized angular coordinates. -/
theorem exists_norm_angularSmoothRadial_linearization_sub_le {β a q : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hq : a ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {h : ℂ}, 0 ≤ h.re → ∀ {H G : ℝ → ℂ} {x : ℝ},
      x ∈ Icc 0 1 → a ≤ (H x).re → a ≤ (G x).re →
      ‖angularSmoothRadial β a h H x-angularSmoothRadial β a h G x+
        ((q:ℂ)^2)⁻¹*(H x-G x)‖ ≤
        K*(‖h‖+‖H x-(q:ℂ)‖+‖G x-(q:ℂ)‖)*‖H x-G x‖ := by
  obtain ⟨K,hK,hVal⟩ := exists_norm_angularRadialLayer_linearization_sub_le hβ ha hq
  refine ⟨K,hK,?_⟩
  intro h hh H G x hx hH hG
  have hB : 0 ≤ (angularLinearRate h x).re := by
    simpa only [angularLinearRate,re_angularPairing_normalizedAngularDirection] using hh
  have hNorm : ‖angularLinearRate h x‖ ≤ ‖h‖ := norm_angularPairing_normalizedAngularDirection_le h hx
  unfold angularSmoothRadial
  rw [angularPositiveRate_eq hH,angularPositiveRate_eq hG]
  exact (hVal hB hH hG).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hNorm le_rfl) le_rfl) hK) (norm_nonneg _))

/-- The tangential derivative of the radial two-point remainder has the same
small factor in the exact weighted derivative coordinate. -/
theorem exists_norm_weightedAngularSmoothRadialDerivative_linearization_sub_le
    {β r a q : ℝ} (hβ : 0 < β) (hr : 0 ≤ r) (ha : 0 < a) (hq : a ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {h : ℂ}, 0 ≤ h.re → ∀ {H d G e : ℝ → ℂ} {x : ℝ},
      x ∈ Icc 0 1 → a ≤ (H x).re → a ≤ (G x).re → ∀ {D : ℝ}, 0 ≤ D →
      ‖H x-G x‖ ≤ D → ‖(angularCenterWeight x^r : ℝ) • (d x-e x)‖ ≤ D →
      ‖(angularCenterWeight x^r : ℝ) •
        (angularSmoothRadialDerivative β a h H d x-angularSmoothRadialDerivative β a h G e x+
          ((q:ℂ)^2)⁻¹*(d x-e x))‖ ≤
        K*(‖h‖+‖H x-(q:ℂ)‖+‖(angularCenterWeight x^r : ℝ) • e x‖)*D := by
  let A := ∫ t in Ioi (0:ℝ), t^(β+1+β-1)*Real.exp (-(a*t^β))
  let B := ∫ t in Ioi (0:ℝ), t^(β+β+β-1)*Real.exp (-(a*t^β))
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le
  have hβ₂ : 0 < β+β := by positivity
  obtain ⟨C,hC,hM⟩ := exists_norm_dampedMomentIntegral_sub_seed_le hβ hβ₂ ha hq
  let K := β*(2*A+B+C)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro h hh H d G e x hx hH hG D hD hVal hDer
  let w := angularCenterWeight x^r
  let c : ℂ := q
  let T := angularLinearRate h x
  let J (t : ℝ) (u : ℂ) := dampedMomentIntegral β t T u
  let S := dampedMomentIntegral β (β+β) 0 c
  have hT : 0 ≤ T.re := by simpa only [T,angularLinearRate,re_angularPairing_normalizedAngularDirection] using hh
  have hNormT : ‖T‖ ≤ ‖h‖ := norm_angularPairing_normalizedAngularDirection_le h hx
  have hW : 0 ≤ w := Real.rpow_nonneg (abs_nonneg _) _
  have hW₁ : w ≤ 1 := Real.rpow_le_one (abs_nonneg _) (angularCenterWeight_le_one hx) hr
  have h1 : ‖J (β+1) (H x)-J (β+1) (G x)‖ ≤ A*D :=
    (norm_dampedMomentIntegral_sub_le hβ (by positivity) ha hT hH hG).trans
      (mul_le_mul_of_nonneg_left hVal hA)
  have h2 : ‖J (β+β) (H x)-S‖ ≤ C*(‖h‖+‖H x-c‖) :=
    (hM hT hH).trans (mul_le_mul_of_nonneg_left (add_le_add hNormT le_rfl) hC)
  have h3 : ‖J (β+β) (H x)-J (β+β) (G x)‖ ≤ B*D :=
    (norm_dampedMomentIntegral_sub_le hβ hβ₂ ha hT hH hG).trans
      (mul_le_mul_of_nonneg_left hVal hB)
  let X := (w:ℂ)*(-(h-conj h)*(J (β+1) (H x)-J (β+1) (G x)))
  let Y := ((w:ℂ)*(d x-e x))*(S-J (β+β) (H x))
  let Z := ((w:ℂ)*e x)*(J (β+β) (H x)-J (β+β) (G x))
  have hX : ‖X‖ ≤ (2*A*‖h‖)*D := by
    unfold X
    rw [norm_mul,Complex.norm_of_nonneg hW,norm_mul,norm_neg]
    have hP : 0 ≤ ‖h-conj h‖*‖J (β+1) (H x)-J (β+1) (G x)‖ := by positivity
    calc
      _ ≤ ‖h-conj h‖*‖J (β+1) (H x)-J (β+1) (G x)‖ := mul_le_of_le_one_left hP hW₁
      _ ≤ 2*‖h‖*(A*D) := mul_le_mul (norm_linearRateDiff_le h) h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hY : ‖Y‖ ≤ (C*(‖h‖+‖H x-c‖))*D := by
    unfold Y
    rw [norm_mul,← Complex.real_smul,norm_sub_rev S]
    exact (mul_le_mul hDer h2 (norm_nonneg _) hD).trans_eq (mul_comm _ _)
  have hZ : ‖Z‖ ≤ (B*‖w • e x‖)*D := by
    unfold Z
    rw [norm_mul,← Complex.real_smul]
    exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans_eq (by ring)
  have hSeed : (β:ℂ)*S = (c^2)⁻¹ := by
    have h := mul_dampedMomentIntegral_seed hβ (ha.trans_le hq)
    simpa only [S,c,two_mul] using h
  have hEq : (w:ℝ) •
      (angularSmoothRadialDerivative β a h H d x-angularSmoothRadialDerivative β a h G e x+
        (c^2)⁻¹*(d x-e x)) = (β:ℂ)*(X+Y-Z) := by
    unfold angularSmoothRadialDerivative
    rw [angularPositiveRate_eq hH,angularPositiveRate_eq hG,angularPositiveRateDerivative_eq hH,
      angularPositiveRateDerivative_eq hG,← hSeed,Complex.real_smul]
    unfold X Y Z J T S
    ring
  let Q := ‖h‖+‖H x-c‖+‖w • e x‖
  have hQ₁ : ‖h‖ ≤ Q := by unfold Q; linarith [norm_nonneg (H x-c),norm_nonneg (w • e x)]
  have hQ₂ : ‖h‖+‖H x-c‖ ≤ Q := by unfold Q; linarith [norm_nonneg (w • e x)]
  have hQ₃ : ‖w • e x‖ ≤ Q := by unfold Q; linarith [norm_nonneg h,norm_nonneg (H x-c)]
  change ‖(w:ℝ) •
      (angularSmoothRadialDerivative β a h H d x-angularSmoothRadialDerivative β a h G e x+
        (c^2)⁻¹*(d x-e x))‖ ≤ K*Q*D
  rw [hEq,norm_mul,Complex.norm_of_nonneg hβ.le]
  calc
    _ ≤ β*((‖X‖+‖Y‖)+‖Z‖) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hβ.le
    _ ≤ β*((2*A*‖h‖+C*(‖h‖+‖H x-c‖)+B*‖w • e x‖)*D) := by
      rw [add_mul,add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hX hY) hZ) hβ.le
    _ ≤ β*((2*A*Q+C*Q+B*Q)*D) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hQ₁ (mul_nonneg zero_le_two hA))
        (mul_le_mul_of_nonneg_left hQ₂ hC)) (mul_le_mul_of_nonneg_left hQ₃ hB)) hD) hβ.le
    _ = _ := by unfold K; ring

end LevyProbe
