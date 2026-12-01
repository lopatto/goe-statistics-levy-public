module

public import Gaussian.DysonPaddedDilation
public import Gaussian.SpectralMeasureEnergyAffine

/-! The normalized padded reference differs from the native Stieltjes transform by remote poles. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- In the native physical energy frame, the full compressed reference
has its original transform plus reciprocal-distance terms of weight (1/N)
from only the added ghosts. -/
theorem spectralMeasureStieltjes_padded_compression_eq {n : ℕ}
    (μ : Measure ℝ) [IsFiniteMeasure μ] (g : Fin n → ℝ) (E : ℝ) {z : ℂ} (hz : 0 < z.im) :
    let M := ((2*n+1:ℕ):ℝ≥0∞)
    let N := ((n+1:ℕ):ℝ≥0∞)
    let a := dysonPaddedEnergyScale n
    let A (x : ℝ) := a*(x-E)
    let ν := (N/M) • μ.map A+M⁻¹ • ∑ k : Fin n, Measure.dirac (A (g k))
    spectralMeasureStieltjes ν ((a:ℂ)*(z-(E:ℂ))) =
      spectralMeasureStieltjes μ z+(((n+1:ℕ):ℂ))⁻¹*∑ k : Fin n, spectralCauchyKernel z (g k) := by
  intro M N a A ν
  let w := (a:ℂ)*(z-(E:ℂ))
  let η : Measure ℝ := μ.map A
  let ψ : Measure ℝ := ∑ k : Fin n, Measure.dirac (A (g k))
  have ha : 0 < a := dysonPaddedEnergyScale_pos n
  have hw : 0 < w.im := by
    rw [show w.im = a*z.im by simp [w,Complex.sub_im]]
    exact mul_pos ha hz
  have hA : Measurable A := (measurable_id.sub_const E).const_mul _
  have hM₀ : M ≠ 0 := by dsimp [M]; exact_mod_cast (Nat.succ_ne_zero (2*n))
  have hNInf : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have hCoef : (N/M).toReal = a := by
    dsimp only [M,N,a,dysonPaddedEnergyScale]
    rw [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  have hF : Integrable (spectralCauchyKernel w) ((N/M) • η) :=
    (integrable_spectralCauchyKernel η hw).smul_measure
      (ENNReal.div_ne_top hNInf hM₀)
  have hDirac (k : Fin n) : Integrable (spectralCauchyKernel w) (Measure.dirac (A (g k))) :=
    integrable_dirac (by simp)
  have hG : Integrable (spectralCauchyKernel w) (M⁻¹ • ψ) :=
    (integrable_finsetSum_measure.2 fun k _ => hDirac k).smul_measure (ENNReal.inv_ne_top.2 hM₀)
  have hTerm (x : ℝ) : spectralCauchyKernel w (A x) = (a:ℂ)⁻¹*spectralCauchyKernel z x := by
    unfold spectralCauchyKernel
    rw [show ((A x:ℝ):ℂ)-w = (a:ℂ)*((x:ℂ)-z) by dsimp [A,w]; push_cast; ring,
      mul_inv_rev,mul_comm]
  have hMReal : M⁻¹.toReal = (((2*n+1:ℕ):ℝ))⁻¹ := by
    rw [ENNReal.toReal_inv,show M.toReal = ((2*n+1:ℕ):ℝ) from ENNReal.toReal_natCast _]
  have hGhostCoeff : (((2*n+1:ℕ):ℂ))⁻¹*(a:ℂ)⁻¹ = (((n+1:ℕ):ℂ))⁻¹ := by
    have hN : (((n+1:ℕ):ℂ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hM : (((2*n+1:ℕ):ℂ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2*n))
    rw [show (a:ℂ) = ((n+1:ℕ):ℂ)/((2*n+1:ℕ):ℂ) by dsimp [a,dysonPaddedEnergyScale]; push_cast; rfl]
    field_simp
  have hMain : spectralMeasureStieltjes η w = (a:ℂ)⁻¹*spectralMeasureStieltjes μ z :=
    spectralMeasureStieltjes_map_energy_affine μ ha E hz
  have hGhost : ∫ x, spectralCauchyKernel w x ∂ψ = ∑ k : Fin n, spectralCauchyKernel w (A (g k)) := by
    unfold ψ
    rw [integral_finsetSum_measure (fun k _ => hDirac k)]
    exact Finset.sum_congr rfl fun k _ => integral_dirac (spectralCauchyKernel w) (A (g k))
  change ∫ x, spectralCauchyKernel w x ∂((N/M) • η+M⁻¹ • ψ) = _
  rw [integral_add_measure hF hG,integral_smul_measure,integral_smul_measure,hCoef,hMReal]
  change a • spectralMeasureStieltjes η w+_ = _
  rw [hMain,Complex.real_smul,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'),one_mul,hGhost]
  simp_rw [hTerm,← Finset.mul_sum,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,← mul_assoc,
    hGhostCoeff]

end LevyProbe
