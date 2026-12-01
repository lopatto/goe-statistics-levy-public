module

public import Gaussian.GOEEmpiricalSpectralMeasure
public import Gaussian.SpectralMeasureFreeCDF
public import Gaussian.FreeSpectralCDF
import Gaussian.AffineLogArgumentDerivative

/-! The measure-based logarithmic primitive agrees with the finite native one. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The Stieltjes transform of the empirical spectral measure is the
finite normalized pole sum in the manuscript's convention. -/
theorem spectralMeasureStieltjes_empiricalSpectralMeasure {n : ℕ} (u : UpperEntries n) (z : ℂ) :
    spectralMeasureStieltjes (empiricalSpectralMeasure u) z = stieltjesVector (eigenvalue u) z := by
  rw [spectralMeasureStieltjes,integral_empiricalSpectralMeasure,Complex.real_smul]
  simp only [stieltjesVector,spectralCauchyKernel,inversePole,Fintype.card_fin,Complex.ofReal_inv,Complex.ofReal_natCast]

/-- `universalityperturbation2`: evaluating the measure-based cumulative
at the finite physical transform gives the exact same full cumulative,
including on the real axis. -/
theorem spectralMeasureFreeCDFAt_empiricalSpectralMeasure_eq_freeBranchCDF {n : ℕ}
    [Nonempty (Fin n)] (u : UpperEntries n) {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 ≤ z.im) :
    let w := freeBranchPoint (eigenvalue u) hs z
    let m := stieltjesVector (eigenvalue u) w
    spectralMeasureFreeCDFAt (empiricalSpectralMeasure u) s z m = freeBranchCDF (eigenvalue u) hs z := by
  let w := freeBranchPoint (eigenvalue u) hs z
  let m := stieltjesVector (eigenvalue u) w
  have hChar : w-(s : ℂ)*m = z := characteristic_freeBranchPoint (eigenvalue u) hs hz
  have hBranch : z+(s : ℂ)*m = w := by rw [← hChar,sub_add_cancel]
  change spectralMeasureFreeCDFAt (empiricalSpectralMeasure u) s z m = _
  rw [spectralMeasureFreeCDFAt,affineFreeCDFAt,hBranch,integral_empiricalSpectralMeasure]
  simp only [affineLogArgument,affineSpectralPosition,id_eq,mul_zero,add_zero,smul_eq_mul]
  unfold freeBranchCDF freeLogPotential freeLogPotentialAtBranch
  change 1-((n : ℝ)⁻¹*∑ i : Fin n, (Complex.log (w-(eigenvalue u i:ℂ))).im+
    ((s : ℂ)*m^2/2).im)/Real.pi =
      1-(((Fintype.card (Fin n) : ℂ)⁻¹ * ∑ i : Fin n, Complex.log (w-(eigenvalue u i:ℂ)))+
        (s : ℂ)*m^2/2).im/Real.pi
  rw [Complex.add_im,Fintype.card_fin,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.im_ofReal_mul,Complex.im_sum]

end LevyProbe
