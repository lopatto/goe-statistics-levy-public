module

public import Gaussian.DeformedShiftNativeMomentCoefficient
public import Gaussian.DeformedShiftSchurMeasuredEvent
public import Gaussian.DeformedShiftDenominatorSizes
public import Gaussian.DeformedShiftNativeMinorLaw
public import Gaussian.DeformedShiftNativeDensity

/-! The actual native Schur law supplies the measured fluctuation event
with arbitrary polynomial probability and the full denominator floor. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology

namespace LevyProbe

/-- Original finite-diagonal regularity yields an actual Schur good event
for every spectral parameter in the native strip. The loss in the
fluctuation scale is the same arbitrarily small power as the chart loss. -/
theorem eventually_exists_gaussianFrom_native_schur_event
    {δ A D : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) (hD : 0 ≤ D) :
    let H := 1/(16*A^2)
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
      RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r →
      (∀ j k, j ≠ k → symmetricFill u j k = 0) →
      ∀ z ∈ deformedShiftNativeRectangle n E₀ r δ H, ∀ i : Fin n,
        let μ := gaussianFrom u t
        let a := |z.im|
        let L := a+t*(1/A)/2
        let d := C*(n : ℝ)^δ*deformedShiftSchurScale (n : ℝ) t a
        let Y (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
        let y₀ := ∫ w, Y w ∂μ
        L ≤ ‖y₀‖ ∧ d ≤ L/2 ∧ ∃ S : Set (UpperEntries n), MeasurableSet S ∧
          μ.real Sᶜ ≤ (n : ℝ)^(-D) ∧ ∀ w ∈ S, ‖Y w-y₀‖ ≤ d ∧ L/2 ≤ ‖Y w‖ := by
  intro H
  let c := 1/A
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hc : 0 < c := by unfold c; positivity
  have hH : H ≤ 1 := by
    unfold H
    refine (div_le_one (by positivity)).2 ?_
    linarith only [one_le_pow₀ hA.le (n := 2)]
  obtain ⟨k,hkD⟩ := exists_nat_ge (2*(D+1)/δ)
  have hk₀ : 0 < (k : ℝ) := (div_pos (by positivity) hδ).trans_le hkD
  have hk : 0 < k := Nat.cast_pos.mp hk₀
  have hkD' : D ≤ (δ/2)*(k : ℝ) := by
    have h := (div_le_iff₀ hδ).1 hkD
    nlinarith only [h]
  let D₀ := 2*(k : ℝ)+2
  let ε := δ/2
  have hε : 0 < ε := half_pos hδ
  obtain ⟨W,hW,hLL⟩ := eventually_exists_gaussianFrom_native_minor_localLaw
    hδ hδ₄ hA hε (D := D₀) (by unfold D₀; positivity)
  obtain ⟨m,hDensity⟩ := eventually_deformedShift_native_density hδ hA
  let Hk := 2*Real.exp 1*(k.factorial : ℝ)*(200000:ℝ)^k
  let Gk := (Real.sqrt 2)^k*(∫ x : ℝ, |x|^k ∂gaussianReal 0 1)
  let C₀ := (3:ℝ)^k*(2^k+2^k+Gk+Hk*((Real.sqrt (A+1))^k+1))
  have hC₀ : 0 < C₀ := (deformedShiftSchur_momentCoefficient_le (M := A) (K := 0) hA₀.le le_rfl k).1
  let C := (C₀+1)*(W+3)
  have hC : 0 < C := by unfold C; positivity
  have hNLim := tendsto_natCast_atTop_atTop (R := ℝ)
  have hP : Tendsto (fun n : ℕ => (n : ℝ)^ε) atTop atTop := (tendsto_rpow_atTop hε).comp hNLim
  refine ⟨C,hC,?_⟩
  filter_upwards [hLL,eventually_ge_atTop m,eventually_gt_atTop (0:ℕ),
    hNLim.eventually_ge_atTop (6/c),hP.eventually_ge_atTop (1:ℝ),
    hP.eventually_ge_atTop (W+2),hP.eventually_ge_atTop (6*(W+2)/c),
    hP.eventually_ge_atTop ((12*Real.sqrt 2/c)^2),hP.eventually_ge_atTop (1200000*Real.sqrt (A+1)/c),
    hP.eventually_ge_atTop (8*A*C)] with n hLL hnm hn hnlarge hP₁ hP₂ hP₃ hP₄ hP₅ hP₆
  intro u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu z hzR i μ a L d Y y₀
  let N := (n : ℝ)
  let P := N^ε
  let K := W*P+2
  let F := deformedShiftSchurScale N t a
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt hn)
  have hP₀ : 0 < P := zero_lt_one.trans_le hP₁
  have hPow (v : ℝ) : N*N^(v-1) = N^v := by
    have h := Real.rpow_add hN 1 (v-1)
    rw [Real.rpow_one,show (1+(v-1))=v by ring] at h
    exact h.symm
  obtain ⟨hzE,hzLow,hzH⟩ := hzR
  have ha : 0 < a := (Real.rpow_pos_of_pos hN _).trans_le hzLow
  have hz := abs_pos.mp ha
  have ha₁ : a ≤ 1 := hzH.trans hH
  obtain ⟨ht,hDen⟩ := hDensity n hnm hn u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu
  obtain ⟨hFreeLo,hFreeHi⟩ := hDen z hzE ha hzH
  obtain ⟨G,hG,hProb,hLoc⟩ := hLL u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu
  let p := μ.real Gᶜ
  have hK : 0 ≤ K := by unfold K; positivity
  have hLocal : ∀ w ∈ G,
      ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤ K/(N*a) :=
    fun w hw => (hLoc w hw z ⟨hzE,hzLow,hzH⟩).2 i
  have hNδ : P^2 = N^δ := by
    unfold P ε
    rw [← Real.rpow_mul_natCast hN.le]
    congr 1
    push_cast
    ring
  have hnt : P^2 ≤ N*t := by
    have hpnt : (N^δ)^2 ≤ N*t := calc
      _ = N*(N^δ*N^(δ-1)) := by rw [mul_left_comm,hPow,pow_two]
      _ ≤ N*(N^δ*η₀) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη₀ (by positivity)) hN.le
      _ ≤ _ := mul_le_mul_of_nonneg_left ht₁ hN.le
    rw [hNδ]
    exact (le_self_pow₀ (by rw [← hNδ]; exact one_le_pow₀ hP₁) (by decide : (2:ℕ) ≠ 0)).trans hpnt
  have hna : P^8 ≤ N*a := by
    calc
      _ = N^(4*δ) := by
        unfold P ε
        rw [← Real.rpow_mul_natCast hN.le]
        congr 1
        push_cast
        ring
      _ = N*N^(4*δ-1) := (hPow _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hzLow hN.le
  have hna₄ : P^4 ≤ N*a := (pow_le_pow_right₀ hP₁ (by decide : (4:ℕ) ≤ 8)).trans hna
  have hNη : 1 ≤ N*a := (one_le_pow₀ hP₁).trans hna₄
  have hInv : N⁻¹ ≤ a := by
    rw [← one_div]
    exact (div_le_iff₀ hN).2 (by simpa only [mul_comm] using hNη)
  have hInv₂ : (N^2)⁻¹ ≤ a/N := by
    refine (le_div_iff₀ hN).2 ?_
    calc
      _ = N⁻¹ := by field_simp
      _ ≤ _ := hInv
  have hp (j : ℕ) (hj : j ≤ k+1) : p ≤ (a/N)^j := by
    have hJ : (j : ℝ) ≤ (k : ℝ)+1 := by exact_mod_cast hj
    calc
      _ ≤ N^(-D₀) := hProb
      _ ≤ N^(-(2*(j : ℝ))) := Real.rpow_le_rpow_of_exponent_le hN₁ (by unfold D₀; linarith only [hJ])
      _ = ((N^2)⁻¹)^j := by
        rw [Real.rpow_neg hN.le,Real.rpow_mul hN.le,Real.rpow_two,Real.rpow_natCast,← inv_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hInv₂ _
  have hp₁ : p ≤ a/N := by simpa only [pow_one] using hp 1 (by omega)
  have hpk : p ≤ (a/N)^k := hp k (by omega)
  obtain ⟨hKsq,hMean,_⟩ := deformedShift_native_denominator_sizes hN ha ht hA₀.le hW.le hc
    hP₁ hP₂ hP₃ hP₄ hP₅ hnt hna₄ hp₁ hnlarge
  have hKS : K ≤ N*a := by
    have h := Real.sqrt_le_sqrt hKsq
    rw [Real.sqrt_sq hK] at h
    have hNaS : 1 ≤ Real.sqrt (N*a) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hNη
    have hsq := Real.sq_sqrt (mul_nonneg hN.le ha.le)
    have hmul := mul_nonneg (Real.sqrt_nonneg (N*a)) (sub_nonneg.2 hNaS)
    exact h.trans (by nlinarith only [hsq,hmul])
  have hS : 0 < F := by unfold F deformedShiftSchurScale; positivity
  have hd : 0 < d := by change 0 < C*N^δ*F; positivity
  have hSa : P^4 ≤ Real.sqrt (N*a) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    rw [← pow_mul]
    exact hna
  have hdL : d ≤ L/2 := by
    have hL : 0 < L := by unfold L; positivity
    calc
      _ = C*P^2*F := by change C*N^δ*F = _; rw [hNδ]
      _ ≤ C*P^2*(4*A*L/Real.sqrt (N*a)) := mul_le_mul_of_nonneg_left
        (deformedShiftSchurScale_le_heightTime_floor hN ht.le ha hA.le) (by positivity)
      _ ≤ C*P^2*(4*A*L/P^4) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hSa) (by positivity)
      _ = 4*A*C*L/P^2 := by field_simp
      _ ≤ L/2 := by
        apply (div_le_iff₀ (sq_pos_of_pos hP₀)).2
        have hpow : 8*A*C ≤ P^2 := hP₆.trans (by nlinarith only [hP₁,mul_nonneg hP₀.le (sub_nonneg.2 hP₁)])
        linarith only [mul_le_mul_of_nonneg_right hpow hL.le]
  have hConst := (deformedShiftSchur_momentCoefficient_le hA₀.le hK k).2
  let Ck := (3:ℝ)^k*((2*K+2)^k+2^k+Gk+Hk*((Real.sqrt (A+1))^k+1))
  have hMoment : (∫ w, ‖Y w-y₀‖^k ∂μ) ≤ Ck*F^k :=
    integral_norm_pow_centered_deformedShiftSchurDenominator_le_native
      u hu i ht.le hz hk hA₀.le hK ha₁ hNη hKS hFreeHi hG hLocal hp₁ hpk
  have hK' : K+1 ≤ (W+3)*P := by
    unfold K
    nlinarith only [hP₁]
  have hC₀pow : C₀ ≤ (C₀+1)^k := by
    refine le_trans (by linarith : C₀ ≤ C₀+1) ?_
    exact le_self_pow₀ (by linarith only [hC₀]) (by omega)
  have hPbudget : P^k ≤ P^(2*k)*N^(-D) := by
    unfold P
    rw [← Real.rpow_mul_natCast hN.le,← Real.rpow_mul_natCast hN.le,← Real.rpow_add hN]
    refine Real.rpow_le_rpow_of_exponent_le hN₁ ?_
    push_cast
    unfold ε
    nlinarith only [hkD']
  have hBd : (∫ w, ‖Y w-y₀‖^k ∂μ) ≤ d^k*N^(-D) := by
    calc
      _ ≤ C₀*(K+1)^k*F^k := hMoment.trans (mul_le_mul_of_nonneg_right hConst (by positivity))
      _ ≤ (C₀+1)^k*((W+3)*P)^k*F^k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hC₀pow (pow_le_pow_left₀ (by positivity) hK' _) (by positivity) (by positivity)
      _ = C^k*F^k*P^k := by unfold C; simp only [mul_pow]; ring
      _ ≤ C^k*F^k*(P^(2*k)*N^(-D)) := mul_le_mul_of_nonneg_left hPbudget (by positivity)
      _ = _ := by
        change _ = (C*N^δ*F)^k*N^(-D)
        rw [← hNδ]
        simp only [C,mul_pow,← pow_mul]
        ring
  obtain ⟨hy₀,S,hS,hPgood,hGood⟩ := exists_deformedShiftSchur_measured_event_of_budgets
    u hu i ht.le hz hk hd hc hK hG hFreeLo hLocal hMean hdL hBd
  exact ⟨hy₀,hdL,S,hS,hPgood,hGood⟩

end LevyProbe
