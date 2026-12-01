module

public import Gaussian.ShortRangeDuhamelPowerScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The square-root time gain absorbs both logarithms and the native
growth of the outer Schur moment and characteristic frequency. -/

@[expose] public section
noncomputable section

open Filter

namespace LevyProbe

theorem exists_eventually_deformedShiftT2_outgoing_power
    {ω κ δ σ A h C D : ℝ} (hω : ω < 1) (hκ : 0 < κ) (hA : 0 ≤ A) (hh : 0 < h)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hMargin : δ+σ < (1-ω)/2) :
    ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let t := N^(ω-1)
      let R := N^κ
      ∀ s M : ℝ, |s| ≤ N^σ → 0 ≤ M → M ≤ D*N^δ →
        C*|s| *M*Real.sqrt t*(2+Real.log (2*R/h))*(10*A+4+Real.log (h/t)) ≤ N^(-c) := by
  let c := ((1-ω)/2-(δ+σ))/4
  have hc : 0 < c := div_pos (sub_pos.mpr hMargin) (by norm_num)
  let L₁ := 2+|Real.log (2/h)|+κ
  let L₂ := 10*A+4+|Real.log h|+(1-ω)
  have hL₁ : 0 ≤ L₁ := by unfold L₁; positivity
  have hL₂ : 0 ≤ L₂ := by unfold L₂; have := sub_pos.mpr hω; positivity
  let K := C*D*L₁*L₂
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLogEv := hCast.eventually ((isLittleO_log_rpow_atTop hc).bound (by norm_num : 0 < (1:ℝ)/2))
  have hTime : Tendsto (fun n : ℕ => (n:ℝ)^(ω-1)) atTop (nhds 0) := by
    have hT : Tendsto (fun n : ℕ => (n:ℝ)^(-(1-ω))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hω)).comp hCast
    simpa only [neg_sub] using hT
  have hRadius : Tendsto (fun n : ℕ => (n:ℝ)^κ) atTop atTop :=
    (tendsto_rpow_atTop hκ).comp hCast
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hLogEv,
    eventually_shortRangeConstant_le_nat_rpow 2 hc, eventually_shortRangeConstant_le_nat_rpow K hc,
    hTime.eventually (Iio_mem_nhds hh),hRadius.eventually (eventually_ge_atTop h)]
    with n hn hLog hTwo hK htBound hRBound
  intro N t R s M hs hM hMp
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN₁
  have hHt : t < h := htBound
  have hHR : h ≤ R := hRBound
  have hY : 0 ≤ Real.log (h/t) := Real.log_nonneg ((le_div_iff₀ ht).mpr (by simpa using hHt.le))
  have hX : 0 ≤ Real.log (2*R/h) := Real.log_nonneg
    ((le_div_iff₀ hh).mpr (by linarith only [hHR,hR]))
  have hRt : Real.log (2*R/h)= Real.log (2/h)+κ*Real.log N := by
    rw [show 2*R/h=(2/h)*R by ring,Real.log_mul (by positivity : (2/h)≠0) hR.ne']
    unfold R
    rw [Real.log_rpow hN]
  have hTh : Real.log (h/t)= Real.log h+(1-ω)*Real.log N := by
    rw [Real.log_div hh.ne' ht.ne']
    unfold t
    rw [Real.log_rpow hN]
    ring
  let L := 1+Real.log N
  have hL : 0 ≤ L := by unfold L; positivity
  have hLp : L ≤ N^c := by
    change ‖Real.log N‖ ≤ (1/2)*‖N^c‖ at hLog
    have hLog' : Real.log N ≤ (1/2)*N^c := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg hlogN,abs_of_nonneg (Real.rpow_nonneg hN.le _)] using hLog
    change 2 ≤ N^c at hTwo
    unfold L
    linarith only [hLog',hTwo]
  have hG₁ : 2+Real.log (2*R/h) ≤ L₁*L := by
    rw [hRt]
    unfold L₁ L
    nlinarith only [le_abs_self (Real.log (2/h)),hlogN,hκ,abs_nonneg (Real.log (2/h)),
      mul_nonneg (abs_nonneg (Real.log (2/h))) hlogN]
  have hG₂ : 10*A+4+Real.log (h/t) ≤ L₂*L := by
    rw [hTh]
    unfold L₂ L
    nlinarith only [le_abs_self (Real.log h),hlogN,hA,sub_pos.mpr hω,
      mul_nonneg (abs_nonneg (Real.log h)) hlogN,mul_nonneg hA hlogN]
  have hRoot : Real.sqrt t=N^((ω-1)/2) := by
    unfold t
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
    congr 2
    ring
  have hSM : |s| *M ≤ N^σ*(D*N^δ) := mul_le_mul hs hMp hM (by positivity)
  have hPos := mul_nonneg (by linarith only [hX] : 0 ≤ 2+Real.log (2*R/h))
    (by linarith only [hY,hA] : 0 ≤ 10*A+4+Real.log (h/t))
  calc
    _ = (C*(|s| *M)*Real.sqrt t)*((2+Real.log (2*R/h))*(10*A+4+Real.log (h/t))) := by ring
    _ ≤ (C*(N^σ*(D*N^δ))*Real.sqrt t)*((L₁*L)*(L₂*L)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSM hC) (Real.sqrt_nonneg _))
        (mul_le_mul hG₁ hG₂ (by linarith only [hY,hA]) (by positivity)) hPos (by positivity)
    _ = K*L^2*N^(-(4*c)) := by
      rw [hRoot]
      calc
        _ = K*L^2*(N^σ*N^δ*N^((ω-1)/2)) := by unfold K; ring
        _ = _ := by rw [← Real.rpow_add hN,← Real.rpow_add hN]; congr 2; unfold c; ring
    _ ≤ N^c*(N^c)^2*N^(-(4*c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hK (pow_le_pow_left₀ hL hLp 2) (sq_nonneg _)
        (Real.rpow_nonneg hN.le _)) (Real.rpow_nonneg hN.le _)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hN.le,← Real.rpow_add hN,← Real.rpow_add hN]
      congr 1
      push_cast
      ring

end LevyProbe
