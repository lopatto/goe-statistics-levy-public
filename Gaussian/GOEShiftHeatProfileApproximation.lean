module

public import Gaussian.GOEShiftGaussianEventually
public import Gaussian.ShiftCompactPrimitivePhysical
public import Gaussian.TruncatedCauchyCompactPrimitive

/-! The actual compactified heat-profile shift test in the GOE approximation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology

namespace LevyProbe

/-- The physical-energy test used for the GOE heat-profile shift. -/
def goeShiftHeatProfileTest (time density cutoff : ℝ≥0) (r : ℝ) : ℝ → ℝ :=
  physicalShiftCutoffTest (density : ℝ) (scaledShiftCutoff r)
    (truncatedCauchyLabelDensity time density cutoff)

/-- An exact polynomial time meets the lower and upper clock bounds. -/
theorem eventually_goeShiftHeatProfileScale_of_exact_time
    {q : ℝ} (hq' : q < 1/128) {density : ℝ≥0}
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, (time n : ℝ) = (n : ℝ)^(64*q-1) ∧
      time n ≤ cutoff n ∧ (time n : ℝ) ≤ r n ∧ 2*r n < (density : ℝ)) :
    ∀ᶠ n : ℕ in atTop, 1*(n : ℝ)^(64*q-1) ≤ (time n : ℝ) ∧ (time n : ℝ) ≤ 1 ∧
      time n ≤ cutoff n ∧ (time n : ℝ) ≤ r n ∧ 2*r n < (density : ℝ) := by
  filter_upwards [hScale,eventually_ge_atTop (1:ℕ)] with n hs hn
  obtain ⟨ht,htc,htr,hr⟩ := hs
  have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨by rw [one_mul,ht],?_,htc,htr,hr⟩
  rw [ht]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith only [hq'])

/-- A lower bound on the heat time suffices for the derivative budgets of
the physical GOE shift test. -/
theorem exists_goeShiftHeatProfileTest_family_bounds_of_time_lower
    {q c : ℝ} (hc : 0 < c) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, c*(n : ℝ)^(64*q-1) ≤ (time n : ℝ) ∧ (time n : ℝ) ≤ 1 ∧
      time n ≤ cutoff n ∧ (time n : ℝ) ≤ r n ∧ 2*r n < (density : ℝ)) :
    ∃ M ≥ 0, ∀ᶠ n : ℕ in atTop,
      let f := goeShiftHeatProfileTest (time n) density (cutoff n) (r n)
      ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      (∀ x ∉ Icc (-6) 6, f x = 0) ∧
      (∀ x : ℝ, 1 < |x| → |x| < 3 → deriv f x = 0 ∧ deriv (deriv f) x = 0) ∧
      (∫ x, |f x|) ≤ M ∧ (∫ x, |deriv f x|) ≤ M ∧
      (∫ x, |deriv (deriv f) x|) ≤ M*(n : ℝ)^(1-64*q) ∧
      (∀ x, |deriv f x| ≤ M*(n : ℝ)^(1-64*q)) := by
  let ρ := (density : ℝ)
  let θ := scaledShiftCutoff (3*ρ)
  have hρ₀ : 0 < ρ := hρ
  have hθ := contDiff_scaledShiftCutoff (3*ρ)
  have hθc : HasCompactSupport θ := hasCompactSupport_scaledShiftCutoff (by positivity)
  have hθ' := (contDiff_infty_iff_deriv.mp hθ).2
  have hθ'' := (contDiff_infty_iff_deriv.mp hθ').2
  obtain ⟨T₁, hT₁⟩ := hθc.deriv.exists_bound_of_continuous hθ'.continuous
  obtain ⟨T₂, hT₂⟩ := hθc.deriv.deriv.exists_bound_of_continuous hθ''.continuous
  have hT₁' (x : ℝ) : |deriv θ x| ≤ T₁ := by simpa only [Real.norm_eq_abs] using hT₁ x
  have hT₂' (x : ℝ) : |deriv (deriv θ) x| ≤ T₂ := by simpa only [Real.norm_eq_abs] using hT₂ x
  have hT₁₀ : 0 ≤ T₁ := (abs_nonneg _).trans (hT₁' 0)
  obtain ⟨K, hK, hCut⟩ := exists_deriv_scaledShiftCutoff_le
  obtain ⟨C₀,C₁,hC₀,hC₁,hNorm⟩ := exists_compactCutoffShiftPrimitive_label_norm_bounds
    hρ hθ hθc (scaledShiftCutoff_mem_Icc (3*ρ)) (K := K) hT₁' hT₂'
  let A₀ := ρ⁻¹*(∫ x, |θ x|)
  let A₁ := (∫ x, |deriv θ x|)+1
  let A₂ := ρ*((∫ x, |deriv (deriv θ) x|)+2*T₁+K+Real.pi*C₁)*c⁻¹
  let B₁ := ρ*(T₁+C₀)*c⁻¹
  let M := A₀+A₁+A₂+B₁
  have hL₀ : 0 ≤ ∫ x, |θ x| := integral_nonneg fun _ => abs_nonneg _
  have hL₁ : 0 ≤ ∫ x, |deriv θ x| := integral_nonneg fun _ => abs_nonneg _
  have hL₂ : 0 ≤ ∫ x, |deriv (deriv θ) x| := integral_nonneg fun _ => abs_nonneg _
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  refine ⟨M, by dsimp only [M]; positivity, ?_⟩
  filter_upwards [hScale, eventually_gt_atTop (0 : ℕ)] with n hs hn
  intro f
  obtain ⟨htLo, ht₁, htc, htr, hr⟩ := hs
  let N := (n : ℝ)
  let χ := scaledShiftCutoff (r n)
  let p := truncatedCauchyLabelDensity (time n) density (cutoff n)
  let g := compactCutoffShiftPrimitive θ χ p
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have ht : 0 < (time n : ℝ) := (mul_pos hc (Real.rpow_pos_of_pos hN _)).trans_le htLo
  have ht' : 0 < time n := ht
  have ht₁' : time n ≤ 1 := ht₁
  have htInv : (time n : ℝ)⁻¹ ≤ c⁻¹*N^(1-64*q) := by
    refine (inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos hN (64*q-1))) htLo).trans_eq ?_
    rw [mul_inv, ← Real.rpow_neg hN.le, show -(64*q-1)=1-64*q by ring]
  have hSmall : 0 < r n := ht.trans_le htr
  have hp := contDiff_truncatedCauchyLabelDensity ht' hρ (ht'.trans_le htc)
  have hχ := contDiff_scaledShiftCutoff (r n)
  have hK' (x : ℝ) : |deriv χ x| ≤ K/(time n : ℝ) :=
    (hCut (r n) hSmall x).trans (div_le_div_of_nonneg_left hK.le ht htr)
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := hNorm (time n) (cutoff n) χ ht' ht₁' htc hχ
    (scaledShiftCutoff_mem_Icc (r n)) hK'
  obtain ⟨hMass,hFirst,hSecond⟩ := integral_abs_derivs_comp_mul_left_real hρ₀ g
  have hF₀ : (∫ x, |f x|) ≤ A₀ := by
    change (∫ x, |g (ρ*x)|) ≤ _
    rw [hMass]
    exact mul_le_mul_of_nonneg_left h₀ (inv_nonneg.mpr hρ₀.le)
  have hF₁ : (∫ x, |deriv f x|) ≤ A₁ := hFirst.le.trans h₁
  have hF₂ : (∫ x, |deriv (deriv f) x|) ≤ A₂*N^(1-64*q) := by
    change (∫ x, |deriv (deriv (fun y => g (ρ*y))) x|) ≤ _
    rw [hSecond]
    refine (mul_le_mul_of_nonneg_left h₂ hρ₀.le).trans ?_
    rw [div_eq_mul_inv,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left htInv (by positivity)).trans_eq (by unfold A₂; ring)
  have hFsup (x : ℝ) : |deriv f x| ≤ B₁*N^(1-64*q) := by
    change |deriv (fun y => g (ρ*y)) x| ≤ _
    rw [(derivs_comp_mul_left_real ρ g x).1, abs_mul, abs_of_pos hρ₀]
    refine (mul_le_mul_of_nonneg_left (h₃ (ρ*x)) hρ₀.le).trans ?_
    rw [div_eq_mul_inv,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left htInv (by positivity)).trans_eq (by unfold B₁; ring)
  have hM₀ : A₀ ≤ M := by dsimp only [M]; linarith only [hA₁,hA₂,hB₁]
  have hM₁ : A₁ ≤ M := by dsimp only [M]; linarith only [hA₀,hA₂,hB₁]
  have hM₂ : A₂ ≤ M := by dsimp only [M]; linarith only [hA₀,hA₁,hB₁]
  have hM₃ : B₁ ≤ M := by dsimp only [M]; linarith only [hA₀,hA₁,hA₂]
  refine ⟨(contDiff_physicalShiftCutoffTest ρ hχ hp).of_le (by simp),
    hasCompactSupport_physicalShiftCutoffTest hρ₀ χ p, ?_, ?_, hF₀.trans hM₀, hF₁.trans hM₁,
    hF₂.trans (mul_le_mul_of_nonneg_right hM₂ (Real.rpow_nonneg hN.le _)), ?_⟩
  · intro x hx
    exact physicalShiftCutoffTest_eq_zero hρ₀ χ p (le_of_not_ge fun hy => hx (abs_le.mp hy))
  · intro x hx₁ hx₃
    exact derivs_physicalShiftCutoffTest_eq_zero hρ₀ hSmall hr hx₁ hx₃ hp
  · intro x
    exact (hFsup x).trans (mul_le_mul_of_nonneg_right hM₃ (Real.rpow_nonneg hN.le _))

/-- The physical truncated-heat primitive has all the support and norm
conditions of the GOE approximation on the mesoscopic time scale. -/
theorem exists_goeShiftHeatProfileTest_family_bounds
    {q : ℝ} (hq' : q < 1/128) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, (time n : ℝ) = (n : ℝ)^(64*q-1) ∧
      time n ≤ cutoff n ∧ (time n : ℝ) ≤ r n ∧ 2*r n < (density : ℝ)) :
    ∃ M ≥ 0, ∀ᶠ n : ℕ in atTop,
      let f := goeShiftHeatProfileTest (time n) density (cutoff n) (r n)
      ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      (∀ x ∉ Icc (-6) 6, f x = 0) ∧
      (∀ x : ℝ, 1 < |x| → |x| < 3 → deriv f x = 0 ∧ deriv (deriv f) x = 0) ∧
      (∫ x, |f x|) ≤ M ∧ (∫ x, |deriv f x|) ≤ M ∧
      (∫ x, |deriv (deriv f) x|) ≤ M*(n : ℝ)^(1-64*q) ∧
      (∀ x, |deriv f x| ≤ M*(n : ℝ)^(1-64*q)) := by
  exact exists_goeShiftHeatProfileTest_family_bounds_of_time_lower (show (0:ℝ)<1 by norm_num)
    hρ time cutoff r (eventually_goeShiftHeatProfileScale_of_exact_time hq' time cutoff r hScale)

/-- The GOE characteristic approximation accepts a lower-bounded heat clock. -/
theorem eventually_norm_charFun_goe_heatProfile_sub_gaussianReal_le_power_of_time_lower
    {q c : ℝ} (hc : 0 < c) (hq : 0 < q) (hq' : q < 1/128) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, c*(n : ℝ)^(64*q-1) ≤ (time n : ℝ) ∧ (time n : ℝ) ≤ 1 ∧
      time n ≤ cutoff n ∧ (time n : ℝ) ≤ r n ∧ 2*r n < (density : ℝ)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, |s| ≤ (n : ℝ)^q →
      let f := goeShiftHeatProfileTest (time n) density (cutoff n) (r n)
      let μ := goe n
      let m := ∫ w, shiftSpectralStatistic f w ∂μ
      ‖charFun (μ.map (shiftSpectralStatistic f)) s -
        charFun (gaussianReal m (goeShiftGaussianVariance f)) s‖ ≤ C*(n : ℝ)^(-3*q) := by
  obtain ⟨M,hM,hBounds⟩ := exists_goeShiftHeatProfileTest_family_bounds_of_time_lower hc hρ time cutoff r hScale
  exact eventually_norm_charFun_goe_shift_sub_gaussianReal_le_power hq hq' hM _ hBounds

/-- The actual heat-profile GOE statistic has a uniform polynomial
characteristic approximation with its finite expectation and exact variance. -/
theorem eventually_norm_charFun_goe_heatProfile_sub_gaussianReal_le_power
    {q : ℝ} (hq : 0 < q) (hq' : q < 1/128) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, (time n : ℝ) = (n : ℝ)^(64*q-1) ∧
      time n ≤ cutoff n ∧ (time n : ℝ) ≤ r n ∧ 2*r n < (density : ℝ)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, |s| ≤ (n : ℝ)^q →
      let f := goeShiftHeatProfileTest (time n) density (cutoff n) (r n)
      let μ := goe n
      let m := ∫ w, shiftSpectralStatistic f w ∂μ
      ‖charFun (μ.map (shiftSpectralStatistic f)) s -
        charFun (gaussianReal m (goeShiftGaussianVariance f)) s‖ ≤ C*(n : ℝ)^(-3*q) := by
  obtain ⟨M,hM,hBounds⟩ := exists_goeShiftHeatProfileTest_family_bounds hq' hρ time cutoff r hScale
  exact eventually_norm_charFun_goe_shift_sub_gaussianReal_le_power hq hq' hM _ hBounds

end LevyProbe
