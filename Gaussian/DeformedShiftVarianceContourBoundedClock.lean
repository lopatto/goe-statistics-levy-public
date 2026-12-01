module

public import Gaussian.DeformedShiftVarianceContourHeatLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Constant-factor changes of the native time and label cutoff preserve
the logarithmic mesoscopic energy and its Hilbert approximation. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace LevyProbe

theorem eventually_deformedShiftVarianceContour_bounded_clock_powers
    {ω₀ ω₁ α ξ b κ K : ℝ} (hα : 0 < α) (hGap : ω₁+α < ω₀)
    (hω₀ : ω₀ < 1) (hκ : 0 < κ)
    (hHeight : ξ+ω₀ ≤ 2*ω₁)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(ω₁-1) ≤ (time n:ℝ) ∧
      (time n:ℝ) ≤ b*(n:ℝ)^(ω₁-1) ∧ time n ≤ cutoff n ∧
      κ*(n:ℝ)^(ω₁+α-1) ≤ r n ∧ r n ≤ K*(n:ℝ)^(ω₁+α-1)) :
    ∀ᶠ n : ℕ in atTop,
      let t := (n:ℝ)^(ω₀-1)
      let ε := (n:ℝ)^(ξ-1)
      0 < n ∧ 0 < time n ∧ time n ≤ 1 ∧ time n ≤ cutoff n ∧ (time n:ℝ) ≤ r n ∧
      (time n:ℝ)/r n ≤ (b/κ)*(n:ℝ)^(-α) ∧ r n/t ≤ K*(n:ℝ)^(ω₁+α-ω₀) ∧
      0 < ε ∧ ε ≤ (time n:ℝ) ∧ ε*t ≤ (time n:ℝ)^2 := by
  have hω₁ : ω₁ < 1 := by linarith only [hα,hGap,hω₀]
  have hξ : ξ ≤ ω₁ := by linarith only [hα,hGap,hHeight]
  have hClock : Tendsto (fun n : ℕ => b*(n:ℝ)^(-(1-ω₁))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      Tendsto.const_mul b ((tendsto_rpow_neg_atTop (sub_pos.mpr hω₁)).comp tendsto_natCast_atTop_atTop)
  have hRatio : Tendsto (fun n : ℕ => (b/κ)*(n:ℝ)^(-α)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      Tendsto.const_mul (b/κ) ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hScale,eventually_gt_atTop (0:ℕ),
    hClock.eventually (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)),
    hRatio.eventually (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with n hs hn hTime₁ hR₁
  obtain ⟨htLo,htHi,htc,hrLo,hrHi⟩ := hs
  let N := (n:ℝ)
  let t := N^(ω₀-1)
  let ε := N^(ξ-1)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt hn)
  have hT : 0 < (time n:ℝ) := (Real.rpow_pos_of_pos hN _).trans_le htLo
  have hr₀ : 0 < κ*N^(ω₁+α-1) := mul_pos hκ (Real.rpow_pos_of_pos hN _)
  have hr : 0 < r n := hr₀.trans_le hrLo
  have hRatio' : (time n:ℝ)/r n ≤ (b/κ)*N^(-α) := by
    calc
      _ ≤ (b*N^(ω₁-1))/(κ*N^(ω₁+α-1)) := div_le_div₀ (hT.le.trans htHi) htHi hr₀ hrLo
      _ = _ := by rw [mul_div_mul_comm,← Real.rpow_sub hN]; congr 2; ring
  have hSlender : r n/t ≤ K*N^(ω₁+α-ω₀) := by
    calc
      _ ≤ (K*N^(ω₁+α-1))/t := div_le_div_of_nonneg_right hrHi (Real.rpow_nonneg hN.le _)
      _ = _ := by unfold t; rw [mul_div_assoc,← Real.rpow_sub hN]; congr 2; ring
  have hHeight' : ε*t ≤ (time n:ℝ)^2 := by
    calc
      _ = N^((ξ-1)+(ω₀-1)) := by unfold ε t; rw [Real.rpow_add hN]
      _ ≤ N^((ω₁-1)*2) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hHeight])
      _ = (N^(ω₁-1))^2 := by rw [← Real.rpow_mul_natCast hN.le]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) htLo _
  have hTime' : time n ≤ 1 := by
    change (time n:ℝ) ≤ 1
    rw [neg_sub] at hTime₁
    exact htHi.trans hTime₁.le
  exact ⟨hn,hT,hTime',htc,(div_le_one hr).mp (hRatio'.trans hR₁.le),hRatio',hSlender,
    Real.rpow_pos_of_pos hN _,
    (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hξ])).trans htLo,hHeight'⟩

theorem eventually_log_le_deformedShiftVarianceContourHilbert_of_bounded_clock
    {ω₀ ω₁ α ξ b κ K : ℝ} (hα : 0 < α) (hGap : ω₁+α < ω₀)
    (hω₀ : ω₀ < 1) (hκ : 0 < κ) (hK : 0 < K)
    (hHeight : ξ+ω₀ ≤ 2*ω₁) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(ω₁-1) ≤ (time n:ℝ) ∧
      (time n:ℝ) ≤ b*(n:ℝ)^(ω₁-1) ∧ time n ≤ cutoff n ∧
      κ*(n:ℝ)^(ω₁+α-1) ≤ r n ∧ r n ≤ K*(n:ℝ)^(ω₁+α-1)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      let f := goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)
      let T := 2*(n:ℝ)^(ω₀-1)
      let H := deformedShiftVarianceContourHilbertKernel (2*(n:ℝ)^(ξ-1))
      c*Real.log (n:ℝ) ≤ ∫ x in Icc (-T) T, f x*(∫ y in Icc (-T) T, deriv f y*H (x-y)) := by
  let ρ := (density:ℝ)
  have hρ₀ : 0 < ρ := hρ
  let gap := ω₀-ω₁-α
  have hg : 0 < gap := by unfold gap; linarith only [hGap]
  obtain ⟨B,hB,hShape⟩ := exists_truncatedCauchyLebesgueDensity_le_time_profile hρ
  obtain ⟨D,hD,hHilbert⟩ := exists_deformedShiftVarianceContourHeatProfileHilbert_lower hρ
  let L := Real.log (ρ/K)
  let c := (1/6:ℝ)^2*(gap/2)
  let E := 12*Real.pi*D^2+16
  have hc : 0 < c := by unfold c; positivity
  have hRatioLimit : Tendsto (fun n : ℕ => (2*B*ρ*(b/κ))*(n : ℝ)^(-α)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using Tendsto.const_mul (2*B*ρ*(b/κ))
      ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop)
  have hCutLimit : Tendsto (fun n : ℕ => (4*K/ρ)*(n:ℝ)^(-gap)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using Tendsto.const_mul (4*K/ρ)
      ((tendsto_rpow_neg_atTop hg).comp tendsto_natCast_atTop_atTop)
  have hLogLimit : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hPower := eventually_deformedShiftVarianceContour_bounded_clock_powers hα hGap hω₀ hκ
    hHeight time cutoff r hScale
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [hPower,hRatioLimit.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hCutLimit.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<2)),
    hLogLimit.eventually (eventually_ge_atTop (-L/(gap/2))),
    hLogLimit.eventually (eventually_ge_atTop (E/(c/4)))] with n hp hRatio hCut hLog hBig
  obtain ⟨hn,ht,_,htc,htr,htratio,hratio,hε,hεt,hεT⟩ := hp
  let N := (n:ℝ)
  let t := N^(ω₀-1)
  let ε := N^(ξ-1)
  let T := 2*t
  let ℓ := r n/ρ
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have ht0 : 0 < (time n:ℝ) := ht
  have ht' : 0 < t := Real.rpow_pos_of_pos hN _
  have hT : 0 < T := mul_pos (by norm_num) ht'
  have hr : 0 < r n := ht0.trans_le htr
  have hℓ : 0 < ℓ := div_pos hr hρ₀
  change (2*B*ρ*(b/κ))*N^(-α) < 1/2 at hRatio
  change (4*K/ρ)*N^(-gap) < 2 at hCut
  change r n/t ≤ K*N^(ω₁+α-ω₀) at hratio
  have hCut' : 4*r n ≤ ρ*T := by
    have h := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 4/ρ)
    have h' : 4/ρ*(r n/t) ≤ 2 := h.trans (by
      change 4/ρ*(K*N^(ω₁+α-ω₀)) ≤ 2
      rw [show ω₁+α-ω₀ = -gap by unfold gap; ring]
      convert hCut.le using 1
      ring)
    have he : (4*r n)/(ρ*t) = 4/ρ*(r n/t) := by ring
    rw [← he] at h'
    simpa only [T,mul_left_comm (2:ℝ) ρ,mul_assoc] using
      (div_le_iff₀ (mul_pos hρ₀ ht')).mp h'
  have hTail : 2*B*(time n:ℝ)/ℓ ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left htratio (by positivity : 0 ≤ 2*B*ρ)
    have he : 2*B*(time n:ℝ)/ℓ = 2*B*ρ*((time n:ℝ)/r n) := by unfold ℓ; rw [div_div_eq_mul_div]; ring
    rw [he]
    exact h.trans (by
      convert hRatio.le using 1
      ring)
  have hScale' : 2*ℓ ≤ T := by
    calc
      2*ℓ = (2*r n)/ρ := by unfold ℓ; ring
      _ ≤ T := (div_le_iff₀ hρ₀).mpr (by linarith only [hCut',hr])
  have hRecip : (ρ/K)*N^gap ≤ T/(2*ℓ) := by
    have hRatio' : r n/t ≤ K*N^(-gap) := by
      rwa [show -gap = ω₁+α-ω₀ by unfold gap; ring]
    apply (le_div_iff₀ (by positivity : 0 < 2*ℓ)).mpr
    calc
      _ = 2*(r n/t)*(N^gap/K)*t := by unfold ℓ; field_simp [hρ₀.ne',hK.ne',ht'.ne']
      _ ≤ 2*(K*N^(-gap))*(N^gap/K)*t := by gcongr
      _ = T := by
        rw [show 2*(K*N^(-gap))*(N^gap/K)*t = 2*(N^(-gap)*N^gap)*t by
          field_simp [hK.ne']]
        rw [← Real.rpow_add hN,neg_add_cancel,Real.rpow_zero,mul_one]
  have hLogT : (gap/2)*Real.log N ≤ Real.log (T/(2*ℓ)) := by
    have h₁ := Real.log_le_log (by positivity : 0 < (ρ/K)*N^gap) hRecip
    rw [Real.log_mul (by positivity : ρ/K ≠ 0) (Real.rpow_pos_of_pos hN _).ne',Real.log_rpow hN] at h₁
    have h₂ := (div_le_iff₀ (half_pos hg)).mp hLog
    change -L ≤ Real.log N*(gap/2) at h₂
    change L+gap*Real.log N ≤ _ at h₁
    linarith only [h₁,h₂]
  let χ (x : ℝ) := scaledShiftCutoff (r n) (ρ*x)
  let p := truncatedCauchyLebesgueDensity (time n) density (cutoff n)
  have hχ : Continuous χ := (contDiff_scaledShiftCutoff _).continuous.comp (continuous_const.mul continuous_id)
  have hpC : Continuous p := (contDiff_truncatedCauchyLebesgueDensity ht hρ (ht.trans_le htc)).continuous
  obtain ⟨hp,hMass⟩ := truncatedCauchyLebesgueDensity_mass ht hρ (ht.trans_le htc)
  have hp₀ : ∀ x, 0 ≤ p x := (truncatedCauchyLebesgueDensity_spec ht hρ (ht.trans_le htc)).1
  have hχRange (x : ℝ) : χ x ∈ Icc (0:ℝ) 1 := scaledShiftCutoff_mem_Icc (r n) (ρ*x)
  have hχCore (x : ℝ) (hx : x ∈ Icc (-ℓ) ℓ) : χ x = 1 := by
    apply scaledShiftCutoff_eq_one hr
    rw [abs_mul,abs_of_pos hρ₀]
    have he : ρ*ℓ = r n := by unfold ℓ; field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_left (abs_le.2 hx) hρ₀.le
  have hTail' : 2*B*(time n:ℝ)/ℓ ≤ (∫ x, p x)/2 := by rw [hMass]; exact hTail
  have hLow := cutoffShiftPrimitive_mesoscopicDifferenceEnergy_log_lower hχ hpC hp hχRange hp₀
    hB.le ht0 hℓ hScale' (fun x => hShape (time n) (cutoff n) x ht htc) hχCore hTail'
  rw [hMass] at hLow
  let f := goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)
  have hLow' : c*Real.log N ≤ mesoscopicDifferenceEnergy f T := by
    apply le_trans _ hLow
    unfold c
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hLogT (sq_nonneg _)
  have hErr : 3*Real.pi*(D/(time n:ℝ))^2*(2*ε)*T ≤ 12*Real.pi*D^2 := by
    have h := mul_le_mul_of_nonneg_left hεT (by positivity : 0 ≤ 12*Real.pi*(D/(time n:ℝ))^2)
    have he : 12*Real.pi*(D/(time n:ℝ))^2*(time n:ℝ)^2 = 12*Real.pi*D^2 := by
      field_simp [ht0.ne']
    rw [he] at h
    convert h using 1
    unfold T
    ring
  have h := hHilbert (time:=time n) (cutoff:=cutoff n) ht htc (r:=r n) (T:=T) (ε:=2*ε)
    hr hT (mul_pos (by norm_num : (0:ℝ)<2) hε) hCut'
  have hBig' := (div_le_iff₀ (show 0 < c/4 by positivity)).mp hBig
  change E ≤ Real.log N*(c/4) at hBig'
  unfold E at hBig'
  change c/4*Real.log N ≤ _
  exact le_trans (by linarith only [hLow',hErr,hBig']) h

end LevyProbe
