module

public import Gaussian.SchurFluctuationAveragingFrobeniusEnvelope

/-! A superpolynomial exceptional probability makes the unconditional
Frobenius fallback negligible at every fixed moment order. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace LevyProbe

/-- A quantitative Frobenius gain on a good event supplies the corresponding
mixed Gaussian Schur moment at the weak row scale. -/
theorem integral_norm_pow_gaussianSchurFluctuation_le_of_FrobeniusEnvelope {n : ℕ}
    (hn : 0 < n) (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    (i : Fin n) {s : ℝ} (hs : 0 ≤ s) (S D : Finset (Fin n)) (E η : ℝ)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hNη : 1 ≤ (n : ℝ)*η)
    {k : ℕ} (hk : 0 < k) (m : ℕ) (hm : D.card ≤ m) (conjugate : Bool)
    (G : Set (UpperEntries n)) (hG : MeasurableSet G)
    {C θ : ℝ} (hC : 0 ≤ C) (hθ : (Real.sqrt ((n : ℝ)*η))⁻¹ ≤ θ) (hθ₁ : θ ≤ 1)
    (hGood : ∀ y ∈ G, ‖alternatingSchurCoefficient y i S D E η‖ ≤
      C*Real.sqrt ((n : ℝ)/η)*θ^D.card)
    (hBad : (gaussianFrom u s).real Gᶜ ≤ (((n : ℝ)^((m+2)*k))⁻¹)) :
    let K := 4*Real.exp 1*(k.factorial : ℝ)*200000*(C+(2 : ℝ)^m)
    let Z (T : Finset (Fin n)) (y : UpperEntries n) :=
      if conjugate then star (gaussianSchurFluctuation y s i T E η)
      else gaussianSchurFluctuation y s i T E η
    (∫ y, ‖maskAlternatingDifference (fun T => Z T y) S D‖^k ∂(gaussianFrom u s)) ≤
      ((K*s/Real.sqrt ((n : ℝ)*η))*θ^D.card)^k := by
  intro K Z
  let N := (n : ℝ)
  let μ := gaussianFrom u s
  let F := Real.sqrt (N/η)*θ^D.card
  let B := (2 : ℝ)^m*(N/η)
  let C₀ := C+(2 : ℝ)^m
  let a := s/N
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (Nat.succ_le_iff.mpr hn)
  have hNη₀ : 0 < N*η := mul_pos hN hη
  have hθ₀ : 0 < θ := (inv_pos.mpr (Real.sqrt_pos.2 hNη₀)).trans_le hθ
  have hθN : N⁻¹ ≤ θ := by
    refine (inv_anti₀ (Real.sqrt_pos.2 hNη₀) ?_).trans hθ
    apply (Real.sqrt_le_left hN.le).2
    calc
      _ ≤ N*1 := mul_le_mul_of_nonneg_left hη₁ hN.le
      _ ≤ N^2 := by nlinarith only [mul_nonneg hN.le (sub_nonneg.mpr hN₁)]
  have hNη' : η⁻¹ ≤ N := (inv_le_iff_one_le_mul₀ hη).2 (by simpa only [mul_comm] using hNη)
  have hF₀ : 0 ≤ F := by unfold F; positivity
  have hF : (N^m)⁻¹ ≤ F := by
    calc
      _ = (N⁻¹)^m := (inv_pow N m).symm
      _ ≤ θ^m := pow_le_pow_left₀ (by positivity) hθN _
      _ ≤ θ^D.card := pow_le_pow_of_le_one hθ₀.le hθ₁ hm
      _ ≤ _ := by
        unfold F
        have hS : 1 ≤ Real.sqrt (N/η) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt ((le_div_iff₀ hη).2
            (by rw [one_mul]; exact hη₁.trans hN₁))
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hS (pow_nonneg hθ₀.le _)
  have hGlob (y : UpperEntries n) : ‖alternatingSchurCoefficient y i S D E η‖ ≤ B :=
    (norm_alternatingSchurCoefficient_le_global y i S D E η hη).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (by positivity))
  have hB : B ≤ (2 : ℝ)^m*N^2 := by
    unfold B
    rw [div_eq_mul_inv,pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNη' hN.le) (by positivity)
  have hExceptional : B^k * μ.real Gᶜ ≤ ((2 : ℝ)^m*F)^k := by
    calc
      _ ≤ (((2 : ℝ)^m*N^2)^k)*((N^((m+2)*k))⁻¹) := mul_le_mul
        (pow_le_pow_left₀ (by positivity) hB _)
        hBad ENNReal.toReal_nonneg (by positivity)
      _ = (((2 : ℝ)^m*N^2)/(N^(m+2)))^k := by
        rw [div_pow,← pow_mul,div_eq_mul_inv]
      _ = ((2 : ℝ)^m*(N^m)⁻¹)^k := by
        rw [pow_add]
        congr 1
        field_simp [hN.ne']
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hF (by positivity)) _
  have hBound := integral_norm_pow_gaussianSchurFluctuation_alternatingDifference_le_of_good
    u hDiag i hs S D E η hη hk conjugate G hG (mul_nonneg hC hF₀)
    (fun y hy => (hGood y hy).trans_eq (by unfold F; ring)) hGlob
  have hAll : (C*F)^k+B^k*μ.real Gᶜ ≤ 2*(C₀*F)^k := by
    rw [two_mul]
    apply add_le_add
    · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) hF₀) _
    · exact hExceptional.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC) hF₀) _)
  have hRowScale : a*Real.sqrt (N/η) = s/Real.sqrt (N*η) := by
    unfold a
    rw [Real.sqrt_div hN.le,Real.sqrt_mul hN.le]
    have hsq := Real.sq_sqrt hN.le
    field_simp [(Real.sqrt_pos.2 hN).ne',(Real.sqrt_pos.2 hη).ne',hN.ne']
    linear_combination s * hsq
  have hFac : 1 ≤ 4*Real.exp 1*(k.factorial : ℝ) := by
    have hExp := (Real.one_le_exp_iff).2 (show (0 : ℝ) ≤ 1 by norm_num)
    have hFact : 1 ≤ (k.factorial : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos k))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hFact) (by positivity : 0 ≤ Real.exp 1),hExp]
  refine hBound.trans ((mul_le_mul_of_nonneg_left hAll (by positivity)).trans ?_)
  calc
    _ = (4*Real.exp 1*(k.factorial : ℝ)) * (200000*a*(C₀*F))^k := by
      simp only [mul_pow]
      ring
    _ ≤ (4*Real.exp 1*(k.factorial : ℝ))^k * (200000*a*(C₀*F))^k := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [pow_one] using pow_le_pow_right₀ hFac (Nat.succ_le_iff.mpr hk)
    _ = _ := by
      rw [← mul_pow]
      congr 1
      unfold K C₀ F
      rw [show 200000*a*((C+(2 : ℝ)^m)*(Real.sqrt (N/η)*θ^D.card)) =
        200000*(C+(2 : ℝ)^m)*(a*Real.sqrt (N/η))*θ^D.card by ring,hRowScale]
      ring

end LevyProbe
