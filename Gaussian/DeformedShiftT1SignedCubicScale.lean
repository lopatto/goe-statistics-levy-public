module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The signed cubic uses the square of the normalized inverse height
rather than the absolute third moment. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- Native size assumptions reduce the four exact signed cubic terms to
their two Ward scales. -/
theorem deformedShift_signedCubicProfile_le
    {N t a p K M C : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hna : 1 ≤ N*a) (hp : 0 ≤ p) (hp' : p ≤ a/N^2)
    (hK : 0 ≤ K) (hSize : K ≤ N*a) (hM : 0 ≤ M) (hC : 0 ≤ C) :
    let q := K/(N*a)
    let b := 2*q+(2/a)*p
    C*t^3*(b^3+(2/a)^3*p)+(6*C*t^2/N)*(b+(2/a)*p)+
      (6*C*t^3/(N*a))*(b*(M+q)+(2/a^2)*p)+
      (8*C*t^3/(N^2*a^2))*(M+q+a⁻¹*p) ≤
      32*C*(K+1)^3*(M+2)*(t^3/(N^2*a^2)+t^2/(N^2*a)) := by
  intro q b
  let v := 1/(N*a)
  let Q := K+1
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hv : 0 < v := by unfold v; positivity
  have hv₁ : v ≤ 1 := div_le_self zero_le_one hna
  have hQ : 1 ≤ Q := by unfold Q; linarith only [hK]
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hQ₃ : Q ≤ Q^3 := le_self_pow₀ hQ (by decide)
  have hQ₃₁ : 1 ≤ Q^3 := hQ.trans hQ₃
  have hq : q ≤ 1 := (div_le_one (by positivity)).2 hSize
  have hq₀ : 0 ≤ q := by unfold q; positivity
  have hNinv : 1/N^2 ≤ v := div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by rw [pow_two]; exact mul_le_mul_of_nonneg_left (ha₁.trans hN) hN₀.le)
  have hp₁ : p/a ≤ v := by
    calc
      _ ≤ (a/N^2)/a := div_le_div_of_nonneg_right hp' ha.le
      _ = 1/N^2 := by field_simp
      _ ≤ _ := hNinv
  have hp₂ : p/a^2 ≤ v := by
    calc
      _ ≤ (a/N^2)/a^2 := div_le_div_of_nonneg_right hp' (by positivity)
      _ = 1/(N*(N*a)) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (le_mul_of_one_le_left (by positivity) hN)
  have hp₃ : p/a^3 ≤ v^2 := by
    calc
      _ ≤ (a/N^2)/a^3 := div_le_div_of_nonneg_right hp' (by positivity)
      _ = _ := by unfold v; field_simp
  have hb₀ : 0 ≤ b := by unfold b q; positivity
  have hb : b ≤ 2*Q*v := calc
    _ = 2*(K*v)+2*(p/a) := by unfold b q v; ring
    _ ≤ 2*(K*v)+2*v := add_le_add le_rfl (mul_le_mul_of_nonneg_left hp₁ (by norm_num))
    _ = _ := by unfold Q; ring
  have h1 : b^3+(2/a)^3*p ≤ 16*Q^3*v^2 := by
    calc
      _ ≤ (2*Q*v)^3+8*v^2 := add_le_add (pow_le_pow_left₀ hb₀ hb 3)
        (by
          have h := mul_le_mul_of_nonneg_left hp₃ (show 0 ≤ (8:ℝ) by norm_num)
          convert h using 1 <;> ring)
      _ = 8*Q^3*v^3+8*v^2 := by ring
      _ ≤ 8*Q^3*v^2+8*Q^3*v^2 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hv.le hv₁ (by decide : (2:ℕ) ≤ 3)) (by positivity)
        · exact mul_le_mul_of_nonneg_right (by linarith only [hQ₃₁]) (sq_nonneg _)
      _ = _ := by ring
  have h2 : b+(2/a)*p ≤ 4*Q^3*v := by
    calc
      _ ≤ 2*Q*v+2*v := add_le_add hb
        ((by ring : (2/a)*p = 2*(p/a)).le.trans (mul_le_mul_of_nonneg_left hp₁ (by norm_num)))
      _ = (2*Q+2)*v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hQ₃,hQ₃₁]) hv.le
  have h3 : b*(M+q)+(2/a^2)*p ≤ 2*Q^3*(M+2)*v := by
    calc
      _ ≤ (2*Q*v)*(M+1)+2*v := add_le_add
        (mul_le_mul hb (add_le_add le_rfl hq) (add_nonneg hM hq₀) (by positivity))
        ((by ring : (2/a^2)*p = 2*(p/a^2)).le.trans (mul_le_mul_of_nonneg_left hp₂ (by norm_num)))
      _ = (2*Q*(M+1)+2)*v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have h := mul_le_mul_of_nonneg_right hQ₃ (show 0 ≤ M+1 by positivity)
        linarith only [h,hQ₃₁]) hv.le
  have h4 : M+q+a⁻¹*p ≤ Q^3*(M+2) := by
    calc
      _ ≤ M+1+1 := add_le_add (add_le_add le_rfl hq)
        ((by ring : a⁻¹*p = p/a).le.trans (hp₁.trans hv₁))
      _ = M+2 := by ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hQ₃₁
  calc
    _ ≤ C*t^3*(16*Q^3*v^2)+(6*C*t^2/N)*(4*Q^3*v)+
        (6*C*t^3/(N*a))*(2*Q^3*(M+2)*v)+
        (8*C*t^3/(N^2*a^2))*(Q^3*(M+2)) :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity)))
        (mul_le_mul_of_nonneg_left h3 (by positivity)))
        (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = C*Q^3*((16+20*(M+2))*(t^3*v^2)+24*(t^2/N*v)) := by unfold v; ring
    _ ≤ C*Q^3*(32*(M+2)*(t^3*v^2)+32*(M+2)*(t^2/N*v)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hM]) (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith only [hM]) (by positivity))
    _ = _ := by unfold v Q; ring

end LevyProbe
