module

public import Gaussian.ShortRangeOmittedDensityScales
public import Gaussian.ShortRangeOmittedOptimizedTail

/-! The four omitted-force terms in (3.51) at their LSY v4 scales. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Interval

namespace LevyProbe

/-- LSY (3.58) at the actual cutoff scale `ℓ/N`, once rigidity bounds the displacement
and the reference imaginary transform is bounded at that height. -/
theorem abs_shortRangeOmittedEnergyShift_le_cutoff_scale
    (μ : Measure ℝ) [IsFiniteMeasure μ] {S : Set ℝ} (hS : MeasurableSet S)
    {N E E' R ℓ L C : ℝ} (hN : 0 < N) (hR : 0 ≤ R) (hℓ : 0 < ℓ) (hC : 0 < C)
    (hL : 0 < L) (hRadius : ℓ/(C*N) ≤ L) (hMove : |E-E'| ≤ R/N) (hSmall : R/N ≤ L/2)
    (hGap : ∀ x ∈ S, L ≤ |E'-x|)
    (hPoisson : (spectralMeasureStieltjes μ ((E':ℂ)+(L:ℂ)*Complex.I)).im ≤ C) :
    |(∫ x in S, (E-x)⁻¹ ∂μ)-(∫ x in S, (E'-x)⁻¹ ∂μ)| ≤ 4*C^2*(R/ℓ) := by
  have h := abs_setIntegral_reciprocal_sub_reciprocal_le μ hS hL (div_nonneg hR hN.le) hSmall hMove hGap
  rw [(integral_shortRangeResolvent_parts μ hL E').2] at h
  have hDen : 1/(N*L) ≤ C/ℓ := by
    apply (div_le_div_iff₀ (mul_pos hN hL) hℓ).2
    have h := (div_le_iff₀ (mul_pos hC hN)).1 hRadius
    nlinarith only [h]
  calc
    _ ≤ 4*(R/N/L)*C := h.trans (mul_le_mul_of_nonneg_left hPoisson (by positivity))
    _ = (4*C*R)*(1/(N*L)) := by rw [div_div]; ring
    _ ≤ (4*C*R)*(C/ℓ) := mul_le_mul_of_nonneg_left hDen (by positivity)
    _ = _ := by ring

/-- LSY (3.17) and the density lower bound turn the center/rank displacement into
the E3 scale using the mass between the two quantiles. -/
theorem abs_shortRangeCenterRate_sub_le_rank_mass
    {E E₀ c D t₀ k N m m₀ : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (ht : 0 < t₀)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc (min E E₀) (max E E₀)))
    (hLow : ∀ x ∈ Icc (min E E₀) (max E E₀), c ≤ ρ x)
    (hMass : (∫ x in min E E₀..max E E₀, ρ x) ≤ k/N)
    (hm : |m₀-m| ≤ (D/t₀)*|E-E₀|) :
    |m₀-m| ≤ (D/c)*(k/(N*t₀)) := by
  let a := min E E₀
  let b := max E E₀
  have hab : a ≤ b := (min_le_left E E₀).trans (le_max_left E E₀)
  have hi : IntervalIntegrable ρ volume a b := hρ.intervalIntegrable_of_Icc hab
  have hl := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c) volume a b) hi hLow
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a) c] at hl
  have hlen : b-a = |E-E₀| := by simpa only [a,b,abs_sub_comm] using max_sub_min_eq_abs E E₀
  rw [hlen] at hl
  have hDist : |E-E₀| ≤ (k/N)/c := (le_div_iff₀ hc).2 (by
    rw [mul_comm (|E-E₀|) c]
    exact hl.trans hMass)
  calc
    _ ≤ (D/t₀)*|E-E₀| := hm
    _ ≤ (D/t₀)*((k/N)/c) := mul_le_mul_of_nonneg_left hDist (div_nonneg hD ht.le)
    _ = _ := by
      by_cases hN : N = 0
      · simp [hN]
      · field_simp

/-- LSY (3.51), with the real-boundary Stieltjes sign and the exact ordinary integrals on
the complement of the short interval. -/
theorem shortRangeOmittedForce_eq_four_terms {ι : Type*} (K : Finset ι)
    (v : ι → ℝ) (μ : Measure ℝ) (S : Set ℝ) (w E E' m m₀ : ℝ) :
    w*∑ j ∈ K, (E-v j)⁻¹+m₀ =
      (w*∑ j ∈ K, (E-v j)⁻¹-(∫ x in S, (E-x)⁻¹ ∂μ))+
      ((∫ x in S, (E-x)⁻¹ ∂μ)-(∫ x in S, (E'-x)⁻¹ ∂μ))+
      (m₀-m)+(m+(∫ x in S, (E'-x)⁻¹ ∂μ)) := by ring

/-- LSY (3.61) from the four signed terms at their stated scales. The prefactor is
their sum and may be used uniformly over time and label. -/
theorem abs_shortRangeOmittedForce_le_LSY_scale {ι : Type*} (K : Finset ι)
    (v : ι → ℝ) (μ : Measure ℝ) (S : Set ℝ) (w E E' m m₀ : ℝ)
    {A₁ A₂ A₃ A₄ ℓ r d R : ℝ}
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄)
    (hℓ : 0 < ℓ) (hr : 0 ≤ r) (hd : 0 ≤ d) (hR : 1 ≤ R)
    (h₁ : |w*∑ j ∈ K, (E-v j)⁻¹-(∫ x in S, (E-x)⁻¹ ∂μ)| ≤ A₁*R*(ℓ⁻¹+r))
    (h₂ : |(∫ x in S, (E-x)⁻¹ ∂μ)-(∫ x in S, (E'-x)⁻¹ ∂μ)| ≤ A₂*R*ℓ⁻¹)
    (h₃ : |m₀-m| ≤ A₃*d)
    (h₄ : |m+(∫ x in S, (E'-x)⁻¹ ∂μ)| ≤ A₄*d) :
    |w*∑ j ∈ K, (E-v j)⁻¹+m₀| ≤ (A₁+A₂+A₃+A₄)*R*(d+ℓ⁻¹+r) := by
  let M := R*(d+ℓ⁻¹+r)
  have hRp : 0 ≤ R := zero_le_one.trans hR
  have hℓp : 0 ≤ ℓ⁻¹ := inv_nonneg.2 hℓ.le
  have hB₁ : A₁*R*(ℓ⁻¹+r) ≤ A₁*M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hd]) hRp) hA₁
  have hB₂ : A₂*R*ℓ⁻¹ ≤ A₂*M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hd,hr]) hRp) hA₂
  have hMd : d ≤ M := calc
    _ ≤ R*d := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hR hd
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hℓp,hr]) hRp
  have hB₃ := mul_le_mul_of_nonneg_left hMd hA₃
  have hB₄ := mul_le_mul_of_nonneg_left hMd hA₄
  rw [shortRangeOmittedForce_eq_four_terms K v μ S w E E' m m₀]
  refine ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add (h₁.trans hB₁) (h₂.trans hB₂)))
      (h₃.trans hB₃))) (h₄.trans hB₄))).trans ?_
  dsimp [M]
  ring_nf
  exact le_rfl

end LevyProbe
