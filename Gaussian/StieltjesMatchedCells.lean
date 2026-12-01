module

public import Gaussian.SpectralMeasureStieltjes
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Stieltjes comparison between ordered particles and their reference mass cells. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- Replacing each particle by a reference cell of equal mass gives a
Stieltjes error bounded by its displacement times the reference Poisson density.
A cell may be atomic, so the result allows genuine outside particles to stay fixed. -/
theorem norm_stieltjesVector_sub_spectralMeasureStieltjes_le_of_cells
    {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (ν : Fin n → Measure ℝ)
    (hMass : ∀ i, (ν i).real univ = (n : ℝ)⁻¹)
    {z : ℂ} (hz : 0 < z.im) {b : ℝ} (hb : 0 ≤ b) (hbz : b ≤ z.im/2)
    (hClose : ∀ i, ∀ᵐ x ∂(ν i), |v i-x| ≤ b) :
    ‖stieltjesVector v z-spectralMeasureStieltjes (∑ i, ν i) z‖ ≤
      (2*b/z.im)*(spectralMeasureStieltjes (∑ i, ν i) z).im := by
  let f := spectralCauchyKernel z
  let C := 2*b/z.im
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hFinite (i : Fin n) : IsFiniteMeasure (ν i) := by
    refine ⟨lt_top_iff_ne_top.mpr ?_⟩
    intro he
    have h := hMass i
    unfold Measure.real at h
    rw [he,ENNReal.toReal_top] at h
    exact (inv_ne_zero hN.ne') h.symm
  have hInt (i : Fin n) : Integrable f (ν i) := by
    letI : IsFiniteMeasure (ν i) := hFinite i
    exact integrable_spectralCauchyKernel (ν i) hz
  have hConst (i : Fin n) : (∫ _ : ℝ, f (v i) ∂(ν i)) =
      (n : ℂ)⁻¹*f (v i) := by
    rw [integral_const,hMass i,RCLike.real_smul_eq_coe_mul,RCLike.ofReal_inv,RCLike.ofReal_natCast]
  have hFin : stieltjesVector v z = ∑ i, ∫ _ : ℝ, f (v i) ∂(ν i) := by
    simp_rw [hConst,← Finset.mul_sum]
    simp only [stieltjesVector,Fintype.card_fin]
    rfl
  have hSum : spectralMeasureStieltjes (∑ i, ν i) z = ∑ i, ∫ x, f x ∂(ν i) :=
    integral_finsetSum_measure (fun i _ => hInt i)
  have hCell (i : Fin n) :
      ‖(∫ _ : ℝ, f (v i) ∂(ν i))-(∫ x, f x ∂(ν i))‖ ≤ C*(∫ x, f x ∂(ν i)).im := by
    letI : IsFiniteMeasure (ν i) := hFinite i
    have hc : Integrable (fun _ : ℝ => f (v i)) (ν i) := integrable_const _
    have hDiff := hc.sub (hInt i)
    have hIm : Integrable (fun x => (f x).im) (ν i) := Complex.imCLM.integrable_comp (hInt i)
    rw [← integral_sub hc (hInt i)]
    calc
      _ ≤ ∫ x, ‖f (v i)-f x‖ ∂(ν i) := norm_integral_le_integral_norm _
      _ ≤ ∫ x, C*(f x).im ∂(ν i) := integral_mono_ae hDiff.norm (hIm.const_mul C)
        ((hClose i).mono fun x hx => norm_spectralCauchyKernel_sub_le_im_of_close hz hb hbz hx)
      _ = _ := by
        rw [integral_const_mul]
        congr 1
        exact integral_im (hInt i)
  change ‖stieltjesVector v z-spectralMeasureStieltjes (∑ i, ν i) z‖ ≤
    C*(spectralMeasureStieltjes (∑ i, ν i) z).im
  rw [hFin,hSum,← Finset.sum_sub_distrib,Complex.im_sum,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hCell i)

end LevyProbe
