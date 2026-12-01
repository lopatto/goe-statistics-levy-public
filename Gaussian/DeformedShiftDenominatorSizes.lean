module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Polynomial separation of the native Schur denominator and the two
Gaussian concentration thresholds. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The native time and height powers leave room for both Gaussian
coordinates and for the local-law deterministic denominator error. -/
theorem deformedShift_native_denominator_sizes
    {N a t power M W c p : ℝ} (hN : 0 < N) (ha : 0 < a) (ht : 0 < t)
    (hM : 0 ≤ M) (hW : 0 ≤ W) (hc : 0 < c)
    (hPower₁ : 1 ≤ power) (hPower₂ : W+2 ≤ power) (hPower₃ : 6*(W+2)/c ≤ power)
    (hPower₄ : (12*Real.sqrt 2/c)^2 ≤ power) (hPower₅ : 1200000*Real.sqrt (M+1)/c ≤ power)
    (hnt : power^2 ≤ N*t) (hna : power^4 ≤ N*a)
    (hp : p ≤ a/N) (hNlarge : 6/c ≤ N) :
    let K := W*power+2
    let L := Real.sqrt power
    let d := (2*L)*(Real.sqrt t*(Real.sqrt N)⁻¹*Real.sqrt 2)
    let q := t/N*(200000*L^2*Real.sqrt (N*(M+K/(N*a))/a))
    K^2 ≤ N*a ∧ K/(N*a)+2/a*p ≤ c/2 ∧ t*K/(N*a)+d+q ≤ t*c/2 := by
  intro K L d q
  let U := W+2
  have hPower : 0 < power := zero_lt_one.trans_le hPower₁
  have hL : 0 < L := Real.sqrt_pos.2 hPower
  have hLsq : L^2 = power := Real.sq_sqrt hPower.le
  have hK : 0 ≤ K := by unfold K; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hKa : K ≤ U*power := by
    change W*power+2 ≤ (W+2)*power
    nlinarith only [hPower₁]
  have hKPower : K ≤ power^2 := hKa.trans ((mul_le_mul_of_nonneg_right hPower₂ hPower.le).trans_eq (by ring))
  have hKsq : K^2 ≤ N*a :=
    (pow_le_pow_left₀ hK hKPower 2).trans ((by ring : (power^2)^2=power^4).le.trans hna)
  have hPower₂₄ : power^2 ≤ power^4 := pow_le_pow_right₀ hPower₁ (by decide : (2:ℕ) ≤ 4)
  have hKone : K/(N*a) ≤ 1 := (div_le_one (mul_pos hN ha)).2 (hKPower.trans (hPower₂₄.trans hna))
  have hKc : K/(N*a) ≤ c/6 := by
    calc
      _ ≤ (U*power)/power^4 := (div_le_div_of_nonneg_right hKa (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hna)
      _ = U/power^3 := by field_simp [hPower.ne']
      _ ≤ U/power := div_le_div_of_nonneg_left hU hPower (by
        simpa only [pow_one] using pow_le_pow_right₀ hPower₁ (by decide : (1:ℕ) ≤ 3))
      _ ≤ c/6 := (div_le_iff₀ hPower).2 (by
        have h := (div_le_iff₀ hc).1 hPower₃
        change 6*U ≤ power*c at h
        nlinarith only [h])
  have hPc : (2/a)*p ≤ c/3 := by
    calc
      _ ≤ (2/a)*(a/N) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 2/N := by field_simp [ha.ne',hN.ne']
      _ ≤ c/3 := (div_le_iff₀ hN).2 (by
        have h := (div_le_iff₀ hc).1 hNlarge
        nlinarith only [h])
  have hDcap : d ≤ t*(c/6) := by
    have hRt : power ≤ Real.sqrt (N*t) := by
      rw [← Real.sqrt_sq hPower.le]
      exact Real.sqrt_le_sqrt hnt
    have hD : d = t*((2*L*Real.sqrt 2)/Real.sqrt (N*t)) := by
      unfold d
      rw [Real.sqrt_mul hN.le]
      have hs := Real.sq_sqrt ht.le
      field_simp [(Real.sqrt_pos.2 hN).ne',(Real.sqrt_pos.2 ht).ne']
      exact hs
    rw [hD]
    apply mul_le_mul_of_nonneg_left _ ht.le
    calc
      _ ≤ (2*L*Real.sqrt 2)/power := div_le_div_of_nonneg_left (by unfold L; positivity) hPower hRt
      _ = (2*Real.sqrt 2)/L := by rw [← hLsq]; field_simp [hL.ne']
      _ ≤ _ := (div_le_iff₀ hL).2 (by
        have h : 12*Real.sqrt 2/c ≤ L := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 12*Real.sqrt 2/c)]
          exact Real.sqrt_le_sqrt hPower₄
        have he := (div_le_iff₀ hc).1 h
        nlinarith only [he])
  have hQcap : q ≤ t*(c/6) := by
    have hs : Real.sqrt (N*(M+K/(N*a))/a) ≤ N*Real.sqrt (M+1)/power^2 := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity,?_⟩
      calc
        _ = N^2*((M+K/(N*a))/(N*a)) := by field_simp [hN.ne']
        _ ≤ N^2*((M+1)/power^4) := mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_right (add_le_add le_rfl hKone) (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hna)) (sq_nonneg _)
        _ = _ := by
          rw [div_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ M+1),← pow_mul]
          norm_num
          ring
    calc
      _ ≤ t/N*(200000*L^2*(N*Real.sqrt (M+1)/power^2)) := by
        unfold q
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (div_nonneg ht.le hN.le)
      _ = t*(200000*Real.sqrt (M+1)/power) := by
        rw [hLsq]
        field_simp [hN.ne',hPower.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hPower).2 (by
        have h := (div_le_iff₀ hc).1 hPower₅
        nlinarith only [h])) ht.le
  refine ⟨hKsq,by linarith only [hKc,hPc],?_⟩
  have h := mul_le_mul_of_nonneg_left hKc ht.le
  rw [← mul_div_assoc] at h
  linarith only [h,hDcap,hQcap]

end LevyProbe
