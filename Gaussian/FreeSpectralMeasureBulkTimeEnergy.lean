module

public import Gaussian.FreeSpectralMeasureDistribution
public import Gaussian.SpectralMeasureBulkBoundary
import Gaussian.ActualInterpolationPhysicalTimeBranch

/-! The same local linear mass controls the physical bulk at every positive variance time. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- Uniform linear initial mass gives the jointly continuous real physical
branch, and the exact canonical free CDF differentiates to its density. -/
theorem freeSpectralMeasureLaw_bulk_timeEnergy
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {T r c : ℝ} {J : Set ℝ}
    (hc : 0 < c) (hr : Real.sqrt T < r) (hJ : IsOpen J)
    (hMass : ∀ E ∈ J, ∀ e : ℝ, |e-E| ≤ Real.sqrt T →
      ∀ y ∈ Ioo (0 : ℝ) r, c*y ≤ μ.real (Icc (e-y) (e+y))) :
    let S := Ioc (0 : ℝ) T
    let m := fun (t e : ℝ) => freeSpectralMeasureStieltjes μ t (e : ℂ)
    let F := fun t e => (freeSpectralMeasureLaw μ t).real (Iic e)
    ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) (S ×ˢ J) ∧
      ∀ t ∈ S, ∀ E ∈ J,
        c/2 ≤ (m t E).im ∧
        spectralMeasureStieltjes μ ((E : ℂ)+(t : ℂ)*m t E) = m t E ∧
        Tendsto (fun η : ℝ => freeSpectralMeasureStieltjes μ t ((E : ℂ)+(η : ℂ)*Complex.I))
          (𝓝[>] (0 : ℝ)) (𝓝 (m t E)) ∧
        HasDerivAt (F t) ((m t E).im/Real.pi) E := by
  intro S m F
  have hSpec (t : ℝ) (ht : t ∈ S) (E : ℝ) (hE : E ∈ J) :=
    freeSpectralMeasureStieltjes_bulk_boundary μ ht.1 hc ((Real.sqrt_le_sqrt ht.2).trans_lt hr)
      (fun e he => hMass E hE e (he.trans (Real.sqrt_le_sqrt ht.2)))
  have hC : ContinuousOn (fun p : ℝ×ℝ => m p.1 p.2) (S ×ˢ J) :=
    continuousOn_spectralMeasure_real_branch_of_im_floor μ (S := S) (J := J) (m := m) (fun _ ht => ht.1) (half_pos hc)
      (fun t ht e he => ⟨(hSpec t ht e he).1,(hSpec t ht e he).2.1⟩)
  refine ⟨hC,?_⟩
  intro t ht E hE
  have hM := hSpec t ht E hE
  refine ⟨hM.1,hM.2.1,hM.2.2,?_⟩
  have hCE : ContinuousOn (m t) J :=
    hC.comp' (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht,hx⟩)
  have hH (e : ℝ) (he : e ∈ J) : 0 < ((e : ℂ)+(t : ℂ)*m t e).im := by
    rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
    exact mul_pos ht.1 ((half_pos hc).trans_le (hSpec t ht e he).1)
  exact hasDerivAt_freeSpectralMeasureCDF_measureReal_Iic μ (freeSpectralMeasureLaw μ t) ht.1
    (fun _ hz => (freeSpectralMeasureLaw_stieltjes μ ht.1.le hz).symm) hJ hE hCE hH
    (fun e he => (hSpec t ht e he).2.1.symm) (fun e he => (hSpec t ht e he).2.2)

end LevyProbe
