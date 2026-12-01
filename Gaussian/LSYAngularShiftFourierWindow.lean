module

public import Gaussian.LSYShiftLogDamping
public import Gaussian.ShortRangeDuhamelPowerScales

/-! Use one Fourier window for the actual deformed and GOE characteristic estimates. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- A positive common frequency exponent fits both angular windows while
retaining a positive power from the linear deformed residual. The
Gaussian variance lower bound controls the shifted GOE law on the
same band, and its undamped approximation is retained for inversion. -/
theorem exists_eventually_lsy_angularShift_fourierWindow
    {σx σz err D Cx Cz cx cz : ℝ}
    (hσx : 0 < σx) (hσz : 0 < σz) (hErr : 0 < err) (hD : 0 < D)
    (hCx : 0 ≤ Cx) (hcx : 0 ≤ cx) (hcz : 0 ≤ cz) :
    ∃ ε e : ℝ, 0 < ε ∧ 0 < e ∧
      ∀ᶠ n : ℕ in atTop,
        let N := (n:ℝ)
        ∀ (μ ν : Measure ℝ) (b : ℝ) (v : ℝ≥0), cz*Real.log N ≤ (v:ℝ) →
        (∀ s, |s| ≤ N^σx →
          ‖charFun μ s‖ ≤ N^(-(cx/2)*s^2)+|s| *(Cx*N^(-err)/(2*Real.pi))+3*N^(-D)) →
        (∀ s, |s| ≤ N^σz →
          ‖charFun ν s-charFun (gaussianReal b v) s‖ ≤ Cz*N^(-(3*σz))) →
        ∀ ξ, |ξ| ≤ N^ε →
          ‖charFun ν (2*Real.pi*ξ)-charFun (gaussianReal b v) (2*Real.pi*ξ)‖ ≤ Cz*N^(-(3*σz)) ∧
          ∀ {a : ℝ}, 0 ≤ a → a ≤ |ξ| →
            ‖charFun μ (2*Real.pi*ξ)‖ ≤ N^(-(2*Real.pi^2*cx*a^2))+(Cx+3)*N^(-e) ∧
            ‖charFun ν (2*Real.pi*ξ)‖ ≤ N^(-(2*Real.pi^2*cz*a^2))+Cz*N^(-(3*σz)) := by
  let ε := min (min σx σz) err/2
  let e := min (err/2) D
  have hε : 0 < ε := half_pos (lt_min (lt_min hσx hσz) hErr)
  have he : 0 < e := lt_min (half_pos hErr) hD
  have hεx : ε < σx := by
    have h := (min_le_left (min σx σz) err).trans (min_le_left σx σz)
    dsimp only [ε]
    linarith only [h,hσx]
  have hεz : ε < σz := by
    have h := (min_le_left (min σx σz) err).trans (min_le_right σx σz)
    dsimp only [ε]
    linarith only [h,hσz]
  have hεe : e ≤ err-ε := by
    have h := min_le_right (min σx σz) err
    have he' := min_le_left (err/2) D
    dsimp only [ε,e]
    linarith only [h,he']
  refine ⟨ε,e,hε,he,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow (2*Real.pi) (sub_pos.mpr hεx),
    eventually_shortRangeConstant_le_nat_rpow (2*Real.pi) (sub_pos.mpr hεz)]
    with n hn hX hZ
  intro N μ ν b v hv hx hz ξ hξ
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hPi : 0 < 2*Real.pi := by positivity
  let s := 2*Real.pi*ξ
  have hs : |s| = (2*Real.pi)*|ξ| := by unfold s; rw [abs_mul,abs_of_pos hPi]
  have hSbound : |s| ≤ (2*Real.pi)*N^ε := by
    rw [hs]
    exact mul_le_mul_of_nonneg_left hξ hPi.le
  have hSwindow {u : ℝ} (hu : 2*Real.pi ≤ N^(u-ε)) : |s| ≤ N^u :=
    hSbound.trans ((mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hN.le _)).trans_eq
      (by rw [← Real.rpow_add hN,sub_add_cancel]))
  have hApprox := hz s (hSwindow hZ)
  refine ⟨hApprox,fun {a} ha hCut => ⟨?_,?_⟩⟩
  · have hAt := hx s (hSwindow hX)
    have hFreq : a^2 ≤ ξ^2 := by simpa only [sq_abs] using pow_le_pow_left₀ ha hCut 2
    have hLog : N^(-(cx/2)*s^2) ≤ N^(-(2*Real.pi^2*cx*a^2)) := by
      apply Real.rpow_le_rpow_of_exponent_le hN₁
      dsimp only [s]
      nlinarith only [mul_le_mul_of_nonneg_left hFreq (show 0 ≤ 2*Real.pi^2*cx by positivity)]
    have hErrTerm : |s| *(Cx*N^(-err)/(2*Real.pi)) ≤ Cx*N^(-e) := by
      calc
        _ = |ξ| *(Cx*N^(-err)) := by rw [hs]; field_simp [hPi.ne']
        _ ≤ N^ε*(Cx*N^(-err)) := mul_le_mul_of_nonneg_right hξ (by positivity)
        _ = Cx*N^(ε-err) := by rw [mul_left_comm,← Real.rpow_add hN,← sub_eq_add_neg]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hεe])) hCx
    have hBad : N^(-D) ≤ N^(-e) :=
      Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg (min_le_right _ _))
    exact hAt.trans ((add_le_add (add_le_add hLog hErrTerm)
      (mul_le_mul_of_nonneg_left hBad (by norm_num))).trans_eq (by ring))
  · exact norm_charFun_fourier_le_of_gaussian_log_approximation ν hN₁ hcz ha hCut v hv hApprox

end LevyProbe
