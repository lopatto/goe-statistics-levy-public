module

public import Gaussian.HermiteNormalizedEnergy
public import Gaussian.GOEHermiteProjectionCenter
public import Gaussian.OscillatorSemicircle
import Mathlib.Analysis.Real.Pi.Bounds

/-! Pointwise semicircle comparison up to the Hermite turning region. -/

@[expose] public section

noncomputable section

open TauCeti

namespace LevyProbe

private theorem hermiteFunction_zero_center_sq_le_one : hermiteFunction 0 0^2 ≤ 1 := by
  have hπ : 1 ≤ Real.pi := (by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le
  have h₁ : 1 ≤ Real.sqrt Real.pi := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hπ
  have h₂ : 1 ≤ Real.sqrt (Real.sqrt Real.pi) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h₁
  have hInv : (1 : ℝ)/Real.sqrt (Real.sqrt Real.pi) ≤ 1 :=
    (div_le_one (zero_lt_one.trans_le h₂)).2 h₂
  rw [hermiteFunction_zero]
  norm_num only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div,neg_zero,Real.exp_zero]
  simpa only [one_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ 1/Real.sqrt (Real.sqrt Real.pi)) hInv 2

private theorem hermiteFunction_center_sq_le_scaled (n : ℕ) :
    hermiteFunction n 0^2 ≤ hermiteFunction 0 0^2/Real.sqrt ((n : ℝ)+1) := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  apply (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt hn.le,le_div_iff₀ hn]
  simpa only [← pow_mul] using hermiteFunction_center_pow_four_le n

/-- The finite Wallis comparison calibrates the normalized oscillator
energy at zero with an error of order one over the dimension. -/
theorem abs_hermiteNormalizedEnergy_center_sub_two_div_pi_le {n : ℕ} (hn : 0 < n) :
    |hermiteNormalizedEnergy n 0-2/Real.pi| ≤ 4/(n : ℝ) := by
  let N := (n : ℝ)
  let A := Real.sqrt (2*N)
  let Q := Real.sqrt (2*N+1)
  let r := A/Q
  let K := hermiteProjectionDiagonal n 0
  let u := hermiteFunction n 0^2
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hQ : 0 < Q := Real.sqrt_pos.2 (by positivity)
  have hAs : A^2=2*N := Real.sq_sqrt (by positivity)
  have hQs : Q^2=2*N+1 := Real.sq_sqrt (by positivity)
  have hAQ : A ≤ Q := Real.sqrt_le_sqrt (by linarith)
  have hr₀ : 0 ≤ r := div_nonneg hA.le hQ.le
  have hr₁ : r ≤ 1 := (div_le_one hQ).2 hAQ
  have hπ : 1 ≤ Real.pi := (by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le
  have hPiInv : Real.pi⁻¹ ≤ 1 := by simpa only [inv_one] using inv_anti₀ zero_lt_one hπ
  have hWall : |K/A-Real.pi⁻¹| ≤ (N*Real.pi)⁻¹ :=
    abs_normalized_hermiteProjectionDiagonal_center_sub_inv_pi_le hn
  have hEnergy : hermiteOscillatorEnergy n 0 = 2*K+u := by
    have h := hermiteProjectionDiagonal_eq_hermiteFunction_energy hn 0
    unfold hermiteOscillatorEnergy
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),sub_zero] at h ⊢
    change K = (deriv (hermiteFunction n) 0^2+2*N*u)/2 at h
    change deriv (hermiteFunction n) 0^2+(2*N+1)*u = 2*K+u
    linarith only [h]
  have hEq : hermiteNormalizedEnergy n 0-2/Real.pi =
      (2*r*(K/A-Real.pi⁻¹)+(2/Real.pi)*(r-1))+u/Q := by
    unfold hermiteNormalizedEnergy
    rw [hEnergy]
    have hq : Real.sqrt (hermiteOscillatorGap n 0) = Q := by
      simp [hermiteOscillatorGap,Q,N]
    rw [hq]
    unfold r
    field_simp [hA.ne',hQ.ne',Real.pi_pos.ne']
    <;> ring
  have hTerm₁ : |2*r*(K/A-Real.pi⁻¹)| ≤ 2/N := by
    have hCoef : 0 ≤ 2*r := mul_nonneg (by norm_num) hr₀
    rw [abs_mul,abs_of_nonneg hCoef]
    refine (mul_le_mul_of_nonneg_left hWall hCoef).trans ?_
    rw [mul_inv,div_eq_mul_inv]
    have hR : r*Real.pi⁻¹ ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hPiInv hr₀
      rw [mul_one] at h
      exact h.trans hr₁
    have hScale := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2*N⁻¹ by positivity)
    linarith only [hScale]
  have hShift : 1-r ≤ 1/(2*N) := by
    have hPos : 0 < Q+A := add_pos hQ hA
    have hDiff : Q-A = 1/(Q+A) := (eq_div_iff hPos.ne').2 (by nlinarith only [hQs,hAs])
    calc
      _ = (Q-A)/Q := by unfold r; field_simp [hQ.ne']
      _ = 1/((Q+A)*Q) := by rw [hDiff,div_div]
      _ ≤ 1/(2*N) := by
        have hS : 2*N ≤ (Q+A)*Q := by nlinarith only [hQs,mul_nonneg hA.le hQ.le]
        exact one_div_le_one_div_of_le (by positivity) hS
  have hTerm₂ : |(2/Real.pi)*(r-1)| ≤ 1/N := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2/Real.pi),abs_of_nonpos (sub_nonpos.mpr hr₁)]
    have h := mul_le_mul_of_nonneg_left hShift (show 0 ≤ 2/Real.pi by positivity)
    have hEq : (2/Real.pi)*(1/(2*N)) = Real.pi⁻¹/N := by
      field_simp [Real.pi_pos.ne',hN.ne']
    refine (by linarith only [h] : (2/Real.pi)*(-(r-1)) ≤ (2/Real.pi)*(1/(2*N))).trans ?_
    rw [hEq]
    exact div_le_div_of_nonneg_right hPiInv hN.le
  have hTerm₃ : |u/Q| ≤ 1/N := by
    have hu : 0 ≤ u := sq_nonneg _
    rw [abs_of_nonneg (div_nonneg hu hQ.le)]
    let R := Real.sqrt (N+1)
    have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
    have hprod : N ≤ R*Q := by
      have h₁ : Real.sqrt N ≤ R := Real.sqrt_le_sqrt (by linarith)
      have h₂ : Real.sqrt N ≤ Q := Real.sqrt_le_sqrt (by linarith)
      have h := mul_le_mul h₁ h₂ (Real.sqrt_nonneg N) hR.le
      simpa only [← pow_two,Real.sq_sqrt hN.le] using h
    calc
      _ ≤ (hermiteFunction 0 0^2/R)/Q := div_le_div_of_nonneg_right
        (hermiteFunction_center_sq_le_scaled n) hQ.le
      _ = hermiteFunction 0 0^2/(R*Q) := by rw [div_div]
      _ ≤ hermiteFunction 0 0^2/N := div_le_div_of_nonneg_left (sq_nonneg _) hN hprod
      _ ≤ _ := div_le_div_of_nonneg_right hermiteFunction_zero_center_sq_le_one hN.le
  rw [hEq]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hTerm₁ hTerm₂)) hTerm₃)
    |>.trans_eq (by ring)

private theorem hermiteNormalizedEnergy_nonneg (n : ℕ) {x : ℝ}
    (hq : 0 ≤ hermiteOscillatorGap n x) : 0 ≤ hermiteNormalizedEnergy n x := by
  unfold hermiteNormalizedEnergy hermiteOscillatorEnergy
  have h := mul_nonneg hq (sq_nonneg (hermiteFunction n x))
  exact div_nonneg (add_nonneg (sq_nonneg _) h) (Real.sqrt_nonneg _)

/-- Bulk diagonal error in oscillator coordinates. The three terms
are integrable up to a turning-point cutoff and have explicit constants. -/
theorem abs_hermiteProjectionDiagonal_sub_oscillatorSemicircleDensity_le {n : ℕ}
    (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (hGap : 1 ≤ hermiteOscillatorGap n x)
    (hSmall : x/(hermiteOscillatorGap n x*Real.sqrt (hermiteOscillatorGap n x)) ≤ 1/2) :
    let q := hermiteOscillatorGap n x
    |hermiteProjectionDiagonal n x-oscillatorSemicircleDensity n x| ≤
      6*x/q+2*Real.sqrt q/(n : ℝ)+7/Real.sqrt q := by
  intro q
  let p := Real.sqrt q
  let E := hermiteNormalizedEnergy n x
  let E₀ := hermiteNormalizedEnergy n 0
  let u := hermiteFunction n x^2
  let N := (n : ℝ)
  let B := x/(q*p)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hqp : 0 < q := zero_lt_one.trans_le hGap
  have hp : 0 < p := Real.sqrt_pos.2 hqp
  have hpq : p^2=q := Real.sq_sqrt hqp.le
  have hπ : (1 : ℝ) ≤ Real.pi := (by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le
  have hEcenter : |E₀-2/Real.pi| ≤ 4/N := abs_hermiteNormalizedEnergy_center_sub_two_div_pi_le hn
  have hE₀ : 0 ≤ E₀ := hermiteNormalizedEnergy_nonneg n (x := 0) (by unfold hermiteOscillatorGap; norm_num; positivity)
  have hE₀b : E₀ ≤ 6 := by
    have hc : 2/Real.pi ≤ 2 := (div_le_iff₀ Real.pi_pos).2 (by linarith only [hπ])
    have hN' : (4 : ℝ)/N ≤ 4 := (div_le_iff₀ hN).2 (by linarith only [hN₁])
    linarith only [(abs_le.mp hEcenter).2,hc,hN']
  have hEerr : |E-E₀| ≤ 2*E₀*B := abs_hermiteNormalizedEnergy_sub_center_le n hx hqp hSmall
  have hEupper : E ≤ 12 := by
    have h := mul_le_mul_of_nonneg_left hSmall (show 0 ≤ 2*E₀ by positivity)
    linarith only [h,(abs_le.mp hEerr).2,hE₀b]
  have hU : u ≤ 12/p := by
    have hEnergy : q*u ≤ hermiteOscillatorEnergy n x :=
      le_add_of_nonneg_left (sq_nonneg _)
    have hEq : hermiteOscillatorEnergy n x = p*E := by
      change hermiteOscillatorEnergy n x = p*(hermiteOscillatorEnergy n x/p)
      field_simp [hp.ne']
    have h := hEnergy.trans (hEq ▸ mul_le_mul_of_nonneg_left hEupper hp.le)
    apply (le_div_iff₀ hp).2
    rw [← hpq,pow_two] at h
    exact (mul_le_mul_iff_right₀ hp).1 (by convert h using 1 <;> ring)
  have hDiag : hermiteProjectionDiagonal n x = (p*E-u)/2 := by
    have h := hermiteProjectionDiagonal_eq_hermiteFunction_energy hn x
    have hEq : p*E = hermiteOscillatorEnergy n x := by
      change p*(hermiteOscillatorEnergy n x/p) = _
      field_simp [hp.ne']
    rw [hEq,h]
    unfold hermiteOscillatorEnergy u
    ring
  have hCirc : oscillatorSemicircleDensity n x = Real.sqrt (q-1)/Real.pi := by
    unfold oscillatorSemicircleDensity q hermiteOscillatorGap
    congr 2
    ring
  have hS : 0 ≤ Real.sqrt (q-1) := Real.sqrt_nonneg _
  have hSp : Real.sqrt (q-1) ≤ p := Real.sqrt_le_sqrt (by linarith)
  have hShift : 0 ≤ p-Real.sqrt (q-1) ∧ p-Real.sqrt (q-1) ≤ 1/p := by
    refine ⟨sub_nonneg.mpr hSp,?_⟩
    have hPos : 0 < p+Real.sqrt (q-1) := add_pos_of_pos_of_nonneg hp hS
    have he : p-Real.sqrt (q-1) = 1/(p+Real.sqrt (q-1)) := (eq_div_iff hPos.ne').2 (by
      nlinarith only [hpq,Real.sq_sqrt (sub_nonneg.mpr hGap)])
    rw [he]
    exact one_div_le_one_div_of_le hp (by linarith only [hS])
  have hA₁ : |(p/2)*(E-E₀)| ≤ 6*x/q := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hp.le (by norm_num : 0 ≤ (2 : ℝ)))]
    refine (mul_le_mul_of_nonneg_left hEerr (div_nonneg hp.le (by norm_num : 0 ≤ (2 : ℝ)))).trans ?_
    have he : (p/2)*(2*E₀*B)=E₀*x/q := by
      unfold B
      field_simp [hp.ne',hqp.ne']
      <;> ring
    rw [he]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE₀b hx) hqp.le
  have hA₂ : |(p/2)*(E₀-2/Real.pi)| ≤ 2*p/N := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hp.le (by norm_num : 0 ≤ (2 : ℝ)))]
    exact (mul_le_mul_of_nonneg_left hEcenter (div_nonneg hp.le (by norm_num : 0 ≤ (2 : ℝ)))).trans_eq (by ring)
  have hA₃ : |-u/2+(p-Real.sqrt (q-1))/Real.pi| ≤ 7/p := by
    have hu : 0 ≤ u := sq_nonneg _
    refine (abs_add_le _ _).trans ?_
    rw [neg_div,abs_neg,abs_of_nonneg (div_nonneg hu (by norm_num : 0 ≤ (2 : ℝ))),
      abs_of_nonneg (div_nonneg hShift.1 Real.pi_pos.le)]
    have hPi : (p-Real.sqrt (q-1))/Real.pi ≤ 1/p :=
      (div_le_div_of_nonneg_right hShift.2 Real.pi_pos.le).trans
        (div_le_self (by positivity) hπ)
    simp only [div_eq_mul_inv] at hU hPi ⊢
    linarith only [hU,hPi]
  rw [hDiag,hCirc]
  have hErr : (p*E-u)/2-Real.sqrt (q-1)/Real.pi =
      ((p/2)*(E-E₀)+(p/2)*(E₀-2/Real.pi))+(-u/2+(p-Real.sqrt (q-1))/Real.pi) := by ring
  rw [hErr]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hA₁ hA₂)) hA₃)

end LevyProbe
