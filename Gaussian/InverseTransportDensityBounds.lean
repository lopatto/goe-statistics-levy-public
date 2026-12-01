module

public import Gaussian.InverseTransportDensityCalculus

/-! Pointwise and dimension-scaled bounds for inverse transported densities. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- A positive lower slope controls the size and the first two derivatives
of the inverse transported density. -/
theorem inverseTransportDensity_bounds
    {mass scale c C B₁ B₂ E : ℝ} (hMass : 0 ≤ mass) (hScale : 0 ≤ scale)
    {slope slope' slope'' inverse : ℝ → ℝ}
    (hc : 0 < c) (h₀ : slope (inverse E) ∈ Icc c C)
    (h₁ : |slope' (inverse E)| ≤ B₁) (h₂ : |slope'' (inverse E)| ≤ B₂) :
    inverseTransportDensity mass slope inverse E ∈ Icc (mass/C) (mass/c) ∧
      |inverseTransportDensityFirst mass scale slope slope' inverse E| ≤ mass*scale*B₁/c^3 ∧
      |inverseTransportDensitySecond mass scale slope slope' slope'' inverse E| ≤
        mass*scale^2*(3*B₁^2+C*B₂)/c^5 := by
  let u := slope (inverse E)
  let v := slope' (inverse E)
  let w := slope'' (inverse E)
  have hu : 0 < u := hc.trans_le h₀.1
  have hC : 0 ≤ C := (hu.trans_le h₀.2).le
  have hV : 0 ≤ B₁ := (abs_nonneg _).trans h₁
  have hW : 0 ≤ B₂ := (abs_nonneg _).trans h₂
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact div_le_div_of_nonneg_left hMass hu h₀.2
  · exact div_le_div_of_nonneg_left hMass hc h₀.1
  · change |-(mass*scale)*v/u^3| ≤ _
    rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (mul_nonneg hMass hScale),abs_of_pos (pow_pos hu _)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hMass hScale))
      (pow_nonneg hu.le _)).trans (div_le_div_of_nonneg_left (by positivity)
        (pow_pos hc _) (pow_le_pow_left₀ hc.le h₀.1 _))
  · change |mass*scale^2*(3*v^2-u*w)/u^5| ≤ _
    rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ mass*scale^2),abs_of_pos (pow_pos hu _)]
    have hA : |3*v^2-u*w| ≤ 3*B₁^2+C*B₂ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 3*v^2),abs_mul,abs_of_pos hu]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := (sq_le_sq₀ (abs_nonneg v) hV).mpr h₁
        simpa only [sq_abs] using h
      · exact mul_le_mul h₀.2 h₂ (abs_nonneg _) (hu.trans_le h₀.2).le
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by positivity))
      (pow_nonneg hu.le _)).trans (div_le_div_of_nonneg_left
        (by positivity) (pow_pos hc _) (pow_le_pow_left₀ hc.le h₀.1 _))

/-- Derivatives of a classical input label path are controlled by the
density derivative scales `1/t₀` and `1/t₀^2`. -/
theorem inverseInputLabel_derivative_scales
    {N t c C B₁ B₂ E : ℝ} (hN : 0 < N) (ht : 0 < t) (hc : 0 < c)
    {density density' density'' rank : ℝ → ℝ}
    (h₀ : density (rank E) ∈ Icc c C)
    (h₁ : |density' (rank E)| ≤ B₁/t) (h₂ : |density'' (rank E)| ≤ B₂/t^2) :
    inverseTransportDensity N⁻¹ density rank E ∈ Icc (1/(N*C)) (1/(N*c)) ∧
      |inverseTransportDensityFirst N⁻¹ N⁻¹ density density' rank E| ≤ B₁/(N^2*c^3*t) ∧
      |inverseTransportDensitySecond N⁻¹ N⁻¹ density density' density'' rank E| ≤
        (3*B₁^2+C*B₂)/(N^3*c^5*t^2) := by
  have hC : 0 < C := hc.trans_le (h₀.1.trans h₀.2)
  have h := inverseTransportDensity_bounds (mass := N⁻¹) (scale := N⁻¹)
    (by positivity) (by positivity) hc h₀ h₁ h₂
  have hLow : N⁻¹/C = 1/(N*C) := by ring
  have hHigh : N⁻¹/c = 1/(N*c) := by ring
  have hFirst : N⁻¹*N⁻¹*(B₁/t)/c^3 = B₁/(N^2*c^3*t) := by ring
  have hSecond : N⁻¹*(N⁻¹)^2*(3*(B₁/t)^2+C*(B₂/t^2))/c^5 =
      (3*B₁^2+C*B₂)/(N^3*c^5*t^2) := by
    field_simp [hN.ne',hc.ne',ht.ne'] <;> ring
  rw [hLow,hHigh,hFirst,hSecond] at h
  exact h

/-- The centered interpolation density inherits the source-scale
first and second derivative bounds from its forward label geometry. -/
theorem inverseInterpolatedDensity_derivative_scales
    {N t c C B₁ B₂ E : ℝ} (hN : 0 < N) (ht : 0 < t) (hc : 0 < c)
    {slope slope' slope'' inverse : ℝ → ℝ}
    (h₀ : slope (inverse E) ∈ Icc (c/N) (C/N))
    (h₁ : |slope' (inverse E)| ≤ B₁/(N^2*t))
    (h₂ : |slope'' (inverse E)| ≤ B₂/(N^3*t^2)) :
    inverseTransportDensity N⁻¹ slope inverse E ∈ Icc (1/C) (1/c) ∧
      |inverseTransportDensityFirst N⁻¹ 1 slope slope' inverse E| ≤ B₁/(c^3*t) ∧
      |inverseTransportDensitySecond N⁻¹ 1 slope slope' slope'' inverse E| ≤
        (3*B₁^2+C*B₂)/(c^5*t^2) := by
  have hC : 0 < C := by
    have hp : 0 < C/N := (div_pos hc hN).trans_le (h₀.1.trans h₀.2)
    have h := mul_pos hp hN
    rwa [div_mul_cancel₀ _ hN.ne'] at h
  have h := inverseTransportDensity_bounds (mass := N⁻¹) (scale := 1)
    (by positivity) (by norm_num) (div_pos hc hN) h₀ h₁ h₂
  have hLow : N⁻¹/(C/N) = 1/C := by field_simp [hN.ne',hC.ne']
  have hHigh : N⁻¹/(c/N) = 1/c := by field_simp [hN.ne',hc.ne']
  have hFirst : N⁻¹*1*(B₁/(N^2*t))/(c/N)^3 = B₁/(c^3*t) := by
    field_simp [hN.ne',hc.ne',ht.ne']
  have hSecond : N⁻¹*1^2*(3*(B₁/(N^2*t))^2+(C/N)*(B₂/(N^3*t^2)))/(c/N)^5 =
      (3*B₁^2+C*B₂)/(c^5*t^2) := by
    field_simp [hN.ne',hc.ne',ht.ne'] <;> ring
  rw [hLow,hHigh,hFirst,hSecond] at h
  exact h

end LevyProbe
