module

public import Gaussian.DeformedShiftT2ExpectedWickHeightBudget

/-! The exact native coefficient envelope fits the paired height budget. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The grouped coefficient error in the actual expected-to-free Wick replacement. -/
def deformedShiftT2ExpectedWickCoefficientEnvelope (A b N K t r V a v : ℝ) : ℝ :=
  let R := min (v/2) (r/4)
  let L₀ := a+t*(1/A)/2
  let L := v+t*(1/A)/2
  let E₀ := (2+12/b)*A*(K+2)/(N*a)
  let E₁ := A*(K+2)/(N*v)
  let E₂ := t*(2*K/(N*v*R)+5/(N*v^2))
  (16*A/(b*L₀))*((E₀+E₁+V)*(4*A*t^2/(R*Real.sqrt (a*v)))/L+
    ((E₀+2*E₁+V)*b⁻¹+E₂)*(2*t+2*A*t^2/Real.sqrt (a*v))/L^2)

/-- The same grouped coefficient estimate is bounded by the positive
separable height profile with constants depending only on regularity and stability. -/
theorem deformedShiftT2ExpectedWickCoefficientEnvelope_le {A b N K t r V a v : ℝ}
    (hA : 1 ≤ A) (hb : 0 < b) (hN : 0 < N) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hr : 0 < r) (hV : 0 ≤ V) (ha : 0 < a) (hv : 0 < v) :
    let U := (K+2)/N
    let D := (2+12/b)*A+A+5
    deformedShiftT2ExpectedWickCoefficientEnvelope A b N K t r V a v ≤
      (64*A^2/b)*deformedShiftT2ExpectedWickHeightProfile A t r (D*U) V b⁻¹ a v := by
  intro U D
  let R := min (v/2) (r/4)
  let L₀ := a+t/(2*A)
  let L := v+t/(2*A)
  let E₀ := (2+12/b)*A*(K+2)/(N*a)
  let E₁ := A*(K+2)/(N*v)
  let E₂ := t*(2*K/(N*v*R)+5/(N*v^2))
  let S := Real.sqrt (a*v)
  let Z := D*U
  have hA₀ := zero_lt_one.trans_le hA
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hL₀ : 0 < L₀ := add_pos_of_pos_of_nonneg ha (by positivity)
  have hL : 0 < L := add_pos_of_pos_of_nonneg hv (by positivity)
  have hS : 0 < S := Real.sqrt_pos.mpr (mul_pos ha hv)
  have hU : 0 ≤ U := by unfold U; positivity
  have hD₀ : (2+12/b)*A ≤ D := le_add_of_nonneg_right (by positivity : 0 ≤ A+5) |>.trans_eq (by unfold D; ring)
  have hC : 0 ≤ (2+12/b)*A := by positivity
  have hD₁ : A ≤ D := by unfold D; linarith only [hC]
  have hD₂ : 5 ≤ D := by unfold D; linarith only [hC,hA]
  have hD : 0 ≤ D := (by norm_num : (0:ℝ) ≤ 5).trans hD₂
  have hZ : 0 ≤ Z := mul_nonneg hD hU
  have hE₀ : E₀ ≤ Z/a := by
    calc
      _ = ((2+12/b)*A)*(U/a) := by unfold E₀ U; simp only [div_eq_mul_inv,mul_inv]; ring
      _ ≤ D*(U/a) := mul_le_mul_of_nonneg_right hD₀ (div_nonneg hU ha.le)
      _ = _ := by unfold Z; ring
  have hE₁ : E₁ ≤ Z/v := by
    calc
      _ = A*(U/v) := by unfold E₁ U; simp only [div_eq_mul_inv,mul_inv]; ring
      _ ≤ D*(U/v) := mul_le_mul_of_nonneg_right hD₁ (div_nonneg hU hv.le)
      _ = _ := by unfold Z; ring
  have hRv : R ≤ v := (min_le_left _ _).trans (half_le_self hv.le)
  have hRV : N*v*R ≤ N*v^2 := by
    rw [show N*v^2 = (N*v)*v by ring]
    exact mul_le_mul_of_nonneg_left hRv (mul_nonneg hN.le hv.le)
  have hE₂ : E₂ ≤ Z*t/(v*R) := by
    have hQ : 5/(N*v^2) ≤ 5/(N*v*R) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hRV
    calc
      _ ≤ t*(2*K/(N*v*R)+5/(N*v*R)) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hQ) ht
      _ = t*((2*K+5)/(N*v*R)) := by rw [add_div]
      _ ≤ t*((D*(K+2))/(N*v*R)) := by
        apply mul_le_mul_of_nonneg_left _ ht
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (show 2*K+5 ≤ 5*(K+2) by linarith only [hK]).trans
          (mul_le_mul_of_nonneg_right hD₂ (by positivity))
      _ = _ := by unfold Z U; simp only [div_eq_mul_inv,mul_inv]; ring
  have hE : E₀+E₁+V ≤ Z/a+Z/v+V := add_le_add (add_le_add hE₀ hE₁) le_rfl
  have hE' : (E₀+2*E₁+V)*b⁻¹+E₂ ≤ (Z/a+2*Z/v+V)*b⁻¹+Z*t/(v*R) := by
    have h := add_le_add (add_le_add hE₀ (mul_le_mul_of_nonneg_left hE₁ (by norm_num : (0:ℝ) ≤ 2)))
      (le_refl V)
    exact add_le_add (mul_le_mul_of_nonneg_right (h.trans_eq (by ring)) (inv_nonneg.mpr hb.le)) hE₂
  let P₁ := t^2/(L*R*S)
  let P₂ := (t+t^2/S)/L^2
  have hP₁ : 0 ≤ P₁ := by unfold P₁; positivity
  have hP₂ : 0 ≤ P₂ := by unfold P₂; positivity
  have hB₁ : (2*t+2*A*t^2/S)/L^2 ≤ (4*A)*P₂ := by
    have hT : 2*t ≤ (4*A)*t := mul_le_mul_of_nonneg_right (by linarith only [hA]) ht
    have hT' : (2*A)*(t^2/S) ≤ (4*A)*(t^2/S) :=
      mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity)
    have hh := div_le_div_of_nonneg_right (add_le_add hT hT') (sq_nonneg L)
    refine (le_of_eq (show (2*t+2*A*t^2/S)/L^2 = (2*t+(2*A)*(t^2/S))/L^2 by ring)).trans ?_
    exact hh.trans_eq (by unfold P₂; ring)
  have hB₀ : (4*A*t^2/(R*S))/L = (4*A)*P₁ := by unfold P₁; simp only [div_eq_mul_inv,mul_inv]; ring
  have hLA {y : ℝ} : y+t*(1/A)/2 = y+t/(2*A) := by simp only [div_eq_mul_inv,mul_inv]; ring
  have hE₂' : 0 ≤ (Z/a+2*Z/v+V)*b⁻¹+Z*t/(v*R) := by positivity
  unfold deformedShiftT2ExpectedWickCoefficientEnvelope
  dsimp only
  rw [hLA (y:=a),hLA (y:=v)]
  change (16*A/(b*L₀))*((E₀+E₁+V)*(4*A*t^2/(R*S))/L+
    ((E₀+2*E₁+V)*b⁻¹+E₂)*(2*t+2*A*t^2/S)/L^2) ≤ _
  rw [mul_div_assoc (E₀+E₁+V), hB₀, mul_div_assoc ((E₀+2*E₁+V)*b⁻¹+E₂)]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ (4*A)*P₁))
    (mul_le_mul hE' hB₁ (by positivity) hE₂')) (by positivity : 0 ≤ 16*A/(b*L₀))).trans_eq ?_
  unfold deformedShiftT2ExpectedWickHeightProfile
  change (16*A/(b*L₀))*((Z/a+Z/v+V)*((4*A)*P₁)+
      ((Z/a+2*Z/v+V)*b⁻¹+Z*t/(v*R))*((4*A)*P₂)) =
    (64*A^2/b)*((L₀)⁻¹*((Z/a+Z/v+V)*t^2/(L*R*S)+
      ((Z/a+2*Z/v+V)*b⁻¹+Z*t/(v*R))*(t+t^2/S)/L^2))
  unfold P₁ P₂
  simp only [div_eq_mul_inv,mul_inv]
  ring

end LevyProbe
