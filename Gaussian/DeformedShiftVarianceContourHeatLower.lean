module

public import Gaussian.DeformedShiftVarianceContourHilbertLower
public import Gaussian.DeformedShiftHeatVarianceLower
public import Gaussian.ShiftMesoscopicTestBounds

/-! The regularized positive Hilbert variance of the native heat-profile
test retains its logarithmic lower bound on the mesoscopic interval. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace LevyProbe

private theorem cutoffShiftPrimitive_eq_of_cutoff_zero_on_interval {χ p : ℝ → ℝ}
    (hχ : Continuous χ) (hp : Continuous p) {x y : ℝ}
    (hCut : ∀ z ∈ [[y,x]], χ z = 0) :
    cutoffShiftPrimitive χ p x = cutoffShiftPrimitive χ p y := by
  let g (z : ℝ) := χ z*p z
  have hg : Continuous g := hχ.mul hp
  have hZ : (∫ z in y..x, g z) = 0 := by
    calc
      _ = ∫ _ : ℝ in y..x, (0:ℝ) := intervalIntegral.integral_congr fun z hz => by
        simp only [g,hCut z hz,zero_mul]
      _ = _ := by simp
  apply sub_eq_zero.mp
  change (∫ z in 0..x, g z)-(∫ z in 0..y, g z) = 0
  rwa [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable 0 x) (hg.intervalIntegrable 0 y)]

theorem exists_deformedShiftVarianceContourHeatProfileHilbert_lower
    {density : ℝ≥0} (hρ : 0 < density) :
    ∃ B > 0, ∀ {time cutoff : ℝ≥0}, 0 < time → time ≤ cutoff →
      ∀ {r T ε : ℝ}, 0 < r → 0 < T → 0 < ε → 4*r ≤ (density:ℝ)*T →
        let f := goeShiftRawHeatProfileTest time density cutoff r
        let H := deformedShiftVarianceContourHilbertKernel ε
        (1/2:ℝ)*mesoscopicDifferenceEnergy f T -
          (3*Real.pi*(B/(time:ℝ))^2*ε*T+16) ≤
          ∫ x in Icc (-T) T, f x*(∫ y in Icc (-T) T, deriv f y*H (x-y)) := by
  obtain ⟨B,hB,hShape⟩ := exists_truncatedCauchyLebesgueDensity_le_time_profile hρ
  refine ⟨B,hB,?_⟩
  intro time cutoff ht htc r T ε hr hT hε hSup f H
  let ρ := (density:ℝ)
  have hρ₀ : 0 < ρ := hρ
  let χ (x : ℝ) := scaledShiftCutoff r (ρ*x)
  let p := truncatedCauchyLebesgueDensity time density cutoff
  have hχ : ContDiff ℝ 1 χ :=
    ((contDiff_scaledShiftCutoff r).comp (contDiff_const.mul contDiff_id)).of_le (by norm_num)
  have hp : ContDiff ℝ 1 p :=
    (contDiff_truncatedCauchyLebesgueDensity ht hρ (ht.trans_le htc)).of_le (by norm_num)
  have hp₀ : ∀ x, 0 ≤ p x := (truncatedCauchyLebesgueDensity_spec ht hρ (ht.trans_le htc)).1
  have hχR (x : ℝ) : χ x ∈ Icc (0:ℝ) 1 := scaledShiftCutoff_mem_Icc r (ρ*x)
  obtain ⟨hIp,hMass⟩ := truncatedCauchyLebesgueDensity_mass ht hρ (ht.trans_le htc)
  obtain ⟨K,hK,hLip⟩ := exists_lipschitzWith_cutoffShiftPrimitive hχ.continuous hp.continuous
    hχR hp₀ hB.le (show 0 < (time:ℝ) from ht) (fun x => hShape time cutoff x ht htc)
  have hf : ContDiff ℝ 1 f := (contDiff_two_cutoffShiftPrimitive hχ hp).of_le (by norm_num)
  have hMass' : (∫ x, χ x*p x) ≤ 1 := by
    rw [← hMass]
    exact integral_mono (integrable_mul_cutoffShiftProfile hχ.continuous.measurable hIp hχR) hIp
      (fun x => mul_le_of_le_one_left (hp₀ x) (hχR x).2)
  have hfSup (x : ℝ) : |f x| ≤ 1 :=
    (abs_cutoffShiftPrimitive_le_cutoffMass hχ.continuous hIp hχR hp₀ x).trans hMass'
  have hCut (x : ℝ) (hx : T/2 ≤ |x|) : χ x = 0 := by
    apply scaledShiftCutoff_eq_zero hr
    rw [abs_mul,abs_of_pos hρ₀]
    have hz := mul_le_mul_of_nonneg_left hx hρ₀.le
    linarith only [hSup,hz]
  have hLeft (x : ℝ) (hx : x ∈ Icc (-T) (-T/2)) : f x = f (-T) := by
    refine cutoffShiftPrimitive_eq_of_cutoff_zero_on_interval hχ.continuous hp.continuous (fun z hz => ?_)
    rw [Set.uIcc_of_le hx.1] at hz
    exact hCut z ((show T/2 ≤ -z by linarith only [hz.2,hx.2]).trans (neg_le_abs _))
  have hRight (x : ℝ) (hx : x ∈ Icc (T/2) T) : f x = f T := by
    refine cutoffShiftPrimitive_eq_of_cutoff_zero_on_interval hχ.continuous hp.continuous (fun z hz => ?_)
    rw [Set.uIcc_comm,Set.uIcc_of_le hx.2] at hz
    exact hCut z ((hx.1.trans hz.1).trans (le_abs_self _))
  simpa only [hK,one_pow,mul_one] using
    deformedShiftVarianceContourHilbert_ge_energy_sub_endpoint hf hT hε hLip.lipschitzOnWith
      (by norm_num : (0:ℝ) ≤ 1) (fun x _ => hfSup x) hLeft hRight

theorem eventually_log_le_deformedShiftVarianceContourHeatProfileHilbert_scaled
    {ω₁ ω₃ α κ C ξ A : ℝ} (hα : 0 < α) (hGap : ω₁+α < ω₃) (hκ : 0 < κ)
    (hC : 0 < C) (hA : 0 < A) (hHeight : ξ+ω₃ ≤ 2*ω₁) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, (time n:ℝ) = (n:ℝ)^(ω₁-1) ∧
      time n ≤ cutoff n ∧ r n = κ*(n:ℝ)^(ω₁+α-1)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      let f := goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)
      let T := C*(n:ℝ)^(ω₃-1)
      let H := deformedShiftVarianceContourHilbertKernel (A*(n:ℝ)^(ξ-1))
      c*Real.log (n:ℝ) ≤ ∫ x in Icc (-T) T, f x*(∫ y in Icc (-T) T, deriv f y*H (x-y)) := by
  obtain ⟨D,hD,hEnergy⟩ := eventually_log_le_heatProfile_mesoscopicDifferenceEnergy
    hα hGap hκ hC hρ time cutoff r hScale
  obtain ⟨B,hB,hHilbert⟩ := exists_deformedShiftVarianceContourHeatProfileHilbert_lower hρ
  let ρ := (density:ℝ)
  have hρ₀ : 0 < ρ := hρ
  have hR : Tendsto (fun n : ℕ => (4*κ)*(n:ℝ)^(ω₁+α-ω₃)) atTop (𝓝 0) := by
    have hgap : 0 < ω₃-(ω₁+α) := by linarith
    simpa only [neg_sub,sub_add_eq_add_sub,Function.comp_apply,mul_zero] using
      Tendsto.const_mul (4*κ) ((tendsto_rpow_neg_atTop hgap).comp tendsto_natCast_atTop_atTop)
  have hL : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨D/4, by positivity,?_⟩
  filter_upwards [hScale,hEnergy,eventually_gt_atTop (0:ℕ),
    hR.eventually (Iio_mem_nhds (mul_pos hρ₀ hC)),
    hL.eventually (eventually_ge_atTop ((3*Real.pi*B^2*A*C+16)/(D/4)))] with n hs he hn hCut hBig
  obtain ⟨htEq,htc,hrEq⟩ := hs
  let N := (n:ℝ)
  let T := C*N^(ω₃-1)
  let ε := A*N^(ξ-1)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt hn)
  have hε : 0 < ε := mul_pos hA (Real.rpow_pos_of_pos hN _)
  have hT : 0 < T := mul_pos hC (Real.rpow_pos_of_pos hN _)
  have ht : 0 < time n := by
    change 0 < (time n:ℝ)
    rw [htEq]
    exact Real.rpow_pos_of_pos hN _
  have hr : 0 < r n := by rw [hrEq]; exact mul_pos hκ (Real.rpow_pos_of_pos hN _)
  have hP : 4*r n ≤ ρ*T := by
    have hEq : 4*r n = (4*κ*N^(ω₁+α-ω₃))*N^(ω₃-1) := by
      rw [show r n = κ*N^(ω₁+α-1) from hrEq,mul_assoc,mul_assoc,← Real.rpow_add hN]
      congr 2
      ring
    rw [hEq,show ρ*T = (ρ*C)*N^(ω₃-1) by unfold T; ring]
    exact mul_le_mul_of_nonneg_right (le_of_lt hCut) (Real.rpow_nonneg hN.le _)
  have hErr : 3*Real.pi*(B/(time n:ℝ))^2*ε*T ≤ 3*Real.pi*B^2*A*C := by
    have hEq : 3*Real.pi*(B/(time n:ℝ))^2*ε*T =
        (3*Real.pi*B^2*A*C)*N^(ξ+ω₃-2*ω₁) := by
      unfold ε T
      rw [show (time n:ℝ) = N^(ω₁-1) from htEq,div_pow,← Real.rpow_mul_natCast hN.le]
      push_cast
      rw [show 3*Real.pi*(B^2/N^((ω₁-1)*2))*(A*N^(ξ-1))*(C*N^(ω₃-1)) =
          (3*Real.pi*B^2*A*C)*(N^(ξ-1)*N^(ω₃-1)/N^((ω₁-1)*2)) by ring]
      rw [← Real.rpow_add hN,← Real.rpow_sub hN]
      congr 2
      ring
    rw [hEq]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by linarith))
  apply le_trans _ (hHilbert ht htc hr hT hε hP)
  have hBig' : 3*Real.pi*B^2*A*C+16 ≤ (D/4)*Real.log (n:ℝ) := by
    exact mul_comm (Real.log (n:ℝ)) (D/4) ▸ (div_le_iff₀ (by positivity : 0 < D/4)).mp hBig
  linarith only [hErr,he,hBig']

theorem eventually_log_le_deformedShiftVarianceContourHeatProfileHilbert
    {ω₁ ω₃ α κ C ξ : ℝ} (hα : 0 < α) (hGap : ω₁+α < ω₃) (hκ : 0 < κ)
    (hC : 0 < C) (hHeight : ξ+ω₃ ≤ 2*ω₁) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, (time n:ℝ) = (n:ℝ)^(ω₁-1) ∧
      time n ≤ cutoff n ∧ r n = κ*(n:ℝ)^(ω₁+α-1)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      let f := goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)
      let T := C*(n:ℝ)^(ω₃-1)
      let H := deformedShiftVarianceContourHilbertKernel ((n:ℝ)^(ξ-1))
      c*Real.log (n:ℝ) ≤ ∫ x in Icc (-T) T, f x*(∫ y in Icc (-T) T, deriv f y*H (x-y)) := by
  simpa only [one_mul] using eventually_log_le_deformedShiftVarianceContourHeatProfileHilbert_scaled
    hα hGap hκ hC (by norm_num : (0:ℝ)<1) hHeight hρ time cutoff r hScale

end LevyProbe
