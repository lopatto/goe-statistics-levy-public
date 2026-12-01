module

public import Gaussian.GOEShiftHeatProfileVariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Logarithmic heat-profile variance on the shrinking deformed bulk interval in LSY v4 (6.8). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace LevyProbe

/-- The genuine uncompactified heat primitive already has logarithmic
unweighted difference energy on the scale of the deformed Dyson time. -/
theorem eventually_log_le_heatProfile_mesoscopicDifferenceEnergy
    {ω₁ ω₃ α κ C : ℝ} (hα : 0 < α) (hGap : ω₁+α < ω₃) (hκ : 0 < κ) (hC : 0 < C)
    {density : ℝ≥0} (hρ : 0 < density) (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, (time n : ℝ) = (n : ℝ)^(ω₁-1) ∧
      time n ≤ cutoff n ∧ r n = κ*(n : ℝ)^(ω₁+α-1)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c*Real.log (n : ℝ) ≤ mesoscopicDifferenceEnergy
        (goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)) (C*(n : ℝ)^(ω₃-1)) := by
  let ρ := (density : ℝ)
  have hρ₀ : 0 < ρ := hρ
  let gap := ω₃-ω₁-α
  have hg : 0 < gap := by dsimp only [gap]; linarith only [hGap]
  obtain ⟨B,hB,hShape⟩ := exists_truncatedCauchyLebesgueDensity_le_time_profile hρ
  let L := Real.log (C*ρ/(2*κ))
  let c := (1/6:ℝ)^2*(gap/2)
  refine ⟨c,by dsimp only [c]; positivity,?_⟩
  have hRatioLimit : Tendsto (fun n : ℕ => (2*B*ρ/κ)*(n : ℝ)^(-α)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using Tendsto.const_mul (2*B*ρ/κ)
      ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop)
  have hLogLimit : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hScale,eventually_gt_atTop (0:ℕ),hRatioLimit.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hLogLimit.eventually (eventually_ge_atTop (-L/(gap/2)))] with n hs hn hRatio hLog
  obtain ⟨htEq,htc,hrEq⟩ := hs
  let N := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt hn)
  have ht : 0 < (time n : ℝ) := by rw [htEq]; exact Real.rpow_pos_of_pos hN _
  have ht' : 0 < time n := ht
  have hc := ht'.trans_le htc
  have hr : 0 < r n := by rw [hrEq]; exact mul_pos hκ (Real.rpow_pos_of_pos hN _)
  let ℓ := r n/ρ
  let T := C*N^(ω₃-1)
  have hℓ : 0 < ℓ := div_pos hr hρ₀
  have hT : 0 < T := mul_pos hC (Real.rpow_pos_of_pos hN _)
  have hTRatio : T/(2*ℓ) = (C*ρ/(2*κ))*N^gap := by
    dsimp only [T,ℓ]
    rw [hrEq,show 2*(κ*N^(ω₁+α-1)/ρ) = (2*κ/ρ)*N^(ω₁+α-1) by ring,
      mul_comm (2*κ/ρ),div_mul_eq_div_div,mul_div_assoc,← Real.rpow_sub hN]
    rw [show (ω₃-1)-(ω₁+α-1) = gap by dsimp only [gap]; ring]
    field_simp [hρ₀.ne',hκ.ne']
  have hLogT : Real.log (T/(2*ℓ)) = L+gap*Real.log N := by
    rw [hTRatio, Real.log_mul (by positivity : C*ρ/(2*κ) ≠ 0) (Real.rpow_pos_of_pos hN _).ne', Real.log_rpow hN]
  have hLogT' : (gap/2)*Real.log N ≤ Real.log (T/(2*ℓ)) := by
    rw [hLogT]
    have ho := (div_le_iff₀ (half_pos hg)).1 hLog
    linarith only [ho]
  have hScale' : 2*ℓ ≤ T := by
    have hpos := div_pos hT (by positivity : 0 < 2*ℓ)
    have hL := (Real.log_nonneg_iff hpos).1 ((mul_nonneg (half_pos hg).le (Real.log_nonneg hN₁)).trans hLogT')
    simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < 2*ℓ)).1 hL
  have hTail : 2*B*(time n : ℝ)/ℓ ≤ 1/2 := by
    have hEq : 2*B*(time n : ℝ)/ℓ = (2*B*ρ/κ)*N^(-α) := by
      dsimp only [ℓ]
      rw [htEq,hrEq,div_div_eq_mul_div,
        show 2*B*N^(ω₁-1)*ρ = (2*B*ρ)*N^(ω₁-1) by ring,
        mul_comm κ,div_mul_eq_div_div,mul_div_assoc,← Real.rpow_sub hN]
      rw [show (ω₁-1)-(ω₁+α-1) = -α by ring]
      ring
    rw [hEq]
    exact le_of_lt hRatio
  let χ (x : ℝ) := scaledShiftCutoff (r n) (ρ*x)
  let p := truncatedCauchyLebesgueDensity (time n) density (cutoff n)
  have hχ : Continuous χ := (contDiff_scaledShiftCutoff _).continuous.comp (continuous_const.mul continuous_id)
  have hpC : Continuous p := (contDiff_truncatedCauchyLebesgueDensity ht' hρ hc).continuous
  obtain ⟨hp,hMass⟩ := truncatedCauchyLebesgueDensity_mass ht' hρ hc
  have hp₀ : ∀ x, 0 ≤ p x := (truncatedCauchyLebesgueDensity_spec ht' hρ hc).1
  have hχRange (x : ℝ) : χ x ∈ Icc (0:ℝ) 1 := scaledShiftCutoff_mem_Icc (r n) (ρ*x)
  have hCut (x : ℝ) (hx : x ∈ Icc (-ℓ) ℓ) : χ x = 1 := by
    apply scaledShiftCutoff_eq_one hr
    rw [abs_mul,abs_of_pos hρ₀]
    have he : ρ*ℓ = r n := by dsimp only [ℓ]; field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_left (abs_le.2 hx) hρ₀.le
  have hMass' : (∫ x, p x) = 1 := hMass
  have hTail' : 2*B*(time n : ℝ)/ℓ ≤ (∫ x, p x)/2 := by rw [hMass']; exact hTail
  have hLow := cutoffShiftPrimitive_mesoscopicDifferenceEnergy_log_lower hχ hpC hp hχRange hp₀
    hB.le ht hℓ hScale' (fun x => hShape (time n) (cutoff n) x ht' htc) hCut hTail'
  rw [hMass'] at hLow
  change c*Real.log N ≤ mesoscopicDifferenceEnergy (cutoffShiftPrimitive χ p) T
  refine le_trans ?_ hLow
  unfold c
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hLogT' (sq_nonneg _)

end LevyProbe
