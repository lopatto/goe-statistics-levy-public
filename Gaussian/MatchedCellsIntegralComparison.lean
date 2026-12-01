module

public import Gaussian.StieltjesMatchedCells

/-! Integration errors for the actual rank-matched probability cells. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

private theorem isFiniteMeasure_of_nonzero_real_univ (μ : Measure ℝ) (h : μ.real univ ≠ 0) :
    IsFiniteMeasure μ := by
  refine ⟨lt_top_iff_ne_top.mpr fun hTop => h ?_⟩
  unfold Measure.real
  rw [hTop,ENNReal.toReal_top]

/-- A pointwise integral error against a comparison weight passes exactly
from equally weighted matching cells to the full reference measure. -/
theorem norm_average_sub_integral_le_of_matchedCells
    {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (ν : Fin n → Measure ℝ)
    (hMass : ∀ i, (ν i).real univ = (n : ℝ)⁻¹)
    (f : ℝ → ℂ) (g : ℝ → ℝ)
    (hF : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], Integrable f μ)
    (hG : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], Integrable g μ)
    {C : ℝ} (hBound : ∀ i, ∀ᵐ x ∂(ν i), ‖f (v i)-f x‖ ≤ C*g x) :
    ‖(n : ℂ)⁻¹*(∑ i, f (v i))-(∫ x, f x ∂(∑ i, ν i))‖ ≤
      C*∫ x, g x ∂(∑ i, ν i) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hFinite (i : Fin n) : IsFiniteMeasure (ν i) :=
    isFiniteMeasure_of_nonzero_real_univ (ν i) (by rw [hMass i]; exact inv_ne_zero hN.ne')
  have hf (i : Fin n) : Integrable f (ν i) := by
    let _ := hFinite i
    exact hF (ν i)
  have hg (i : Fin n) : Integrable g (ν i) := by
    let _ := hFinite i
    exact hG (ν i)
  have hConst (i : Fin n) : (∫ _ : ℝ, f (v i) ∂(ν i)) = (n : ℂ)⁻¹*f (v i) := by
    rw [integral_const,hMass i,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  have hFin : (n : ℂ)⁻¹*(∑ i, f (v i)) = ∑ i, ∫ _ : ℝ, f (v i) ∂(ν i) := by
    simp only [hConst,Finset.mul_sum]
  have hCell (i : Fin n) :
      ‖(∫ _ : ℝ, f (v i) ∂(ν i))-(∫ x, f x ∂(ν i))‖ ≤ C*(∫ x, g x ∂(ν i)) := by
    let _ := hFinite i
    have hc : Integrable (fun _ : ℝ => f (v i)) (ν i) := integrable_const _
    rw [← integral_sub hc (hf i)]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae (hc.sub (hf i)).norm ((hg i).const_mul C) (hBound i)
  rw [hFin,integral_finsetSum_measure (fun i _ => hf i),integral_finsetSum_measure (fun i _ => hg i),
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hCell i)

/-- The squared-pole average has one additional height loss relative to
ordinary Stieltjes comparison, with the same exact matching mass weight. -/
theorem norm_squaredPoleAverage_sub_spectralIntegral_le_of_cells
    {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (ν : Fin n → Measure ℝ)
    (hMass : ∀ i, (ν i).real univ = (n : ℝ)⁻¹)
    {z : ℂ} (hz : 0 < z.im) {b : ℝ} (hb : 0 ≤ b) (hbz : b ≤ z.im/2)
    (hClose : ∀ i, ∀ᵐ x ∂(ν i), |v i-x| ≤ b) :
    ‖(n : ℂ)⁻¹*(∑ i, (spectralCauchyKernel z (v i))^2)-
        (∫ x, (spectralCauchyKernel z x)^2 ∂(∑ i, ν i))‖ ≤
      (4*b/z.im^2)*(spectralMeasureStieltjes (∑ i, ν i) z).im := by
  let f := spectralCauchyKernel z
  let g := fun x => (f x).im
  have hF (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (fun x => (f x)^2) μ :=
    Integrable.of_bound ((continuous_spectralCauchyKernel hz).pow 2).aestronglyMeasurable
      (z.im⁻¹^2) (ae_of_all _ fun x => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_spectralCauchyKernel_le_inv_height hz x) 2)
  have hG (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable g μ :=
    Complex.imCLM.integrable_comp (integrable_spectralCauchyKernel μ hz)
  have hPoint (x y : ℝ) (hxy : |y-x| ≤ b) : ‖(f y)^2-(f x)^2‖ ≤ (4*b/z.im^2)*g x := by
    have he : (f y)^2-(f x)^2 = (f y-f x)*(f y+f x) := by ring
    rw [he,norm_mul]
    have hA := norm_spectralCauchyKernel_sub_le_im_of_close hz hb hbz hxy
    have hB := (norm_add_le (f y) (f x)).trans (add_le_add
      (norm_spectralCauchyKernel_le_inv_height hz y) (norm_spectralCauchyKernel_le_inv_height hz x))
    refine (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA)).trans_eq ?_
    change (2*b/z.im)*(g x)*(z.im⁻¹+z.im⁻¹) = (4*b/z.im^2)*g x
    field_simp [hz.ne']
    ring
  have h := norm_average_sub_integral_le_of_matchedCells hn v ν hMass
    (fun x => (f x)^2) g hF hG (fun i => (hClose i).mono fun x hx => hPoint x (v i) hx)
  have hFinite (i : Fin n) : IsFiniteMeasure (ν i) :=
    isFiniteMeasure_of_nonzero_real_univ (ν i) (by rw [hMass i]; exact inv_ne_zero (Nat.cast_pos.mpr hn).ne')
  let _ : ∀ i, IsFiniteMeasure (ν i) := hFinite
  have hg := integral_im (integrable_spectralCauchyKernel (∑ i, ν i) hz)
  change (∫ x, g x ∂(∑ i, ν i)) = (spectralMeasureStieltjes (∑ i, ν i) z).im at hg
  rwa [hg] at h

end LevyProbe
