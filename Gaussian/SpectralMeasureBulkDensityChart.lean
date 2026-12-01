module

public import Gaussian.SpectralMeasureFreeCDF
public import Gaussian.SpectralMeasureSpatialDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The physical logarithmic cumulative and its density on a mixed bulk interval. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace LevyProbe

/-- Stable real physical data give the exact local cumulative increments
and the uniform spatial Lipschitz bound of the true bulk density. -/
theorem spectralMeasure_bulkDensityChart_of_physical_bounds
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {s lo hi B b : ℝ} (hs : 0 < s) (hb : 0 < b)
    {m : ℝ → ℂ} (hC : ContinuousOn m (Ioo lo hi))
    (hM : ∀ e ∈ Ioo lo hi, 0 < (m e).im ∧
      m e = spectralMeasureStieltjes μ ((e : ℂ)+(s : ℂ)*m e))
    (hK : ∀ e ∈ Ioo lo hi,
      let w := (e : ℂ)+(s : ℂ)*m e
      let K := ∫ a, (spectralCauchyKernel w a)^2 ∂μ
      ‖K‖ ≤ B ∧ b ≤ (1-(s : ℂ)*K).re) :
    let F := fun e : ℝ => spectralMeasureFreeCDFAt μ s (e : ℂ) (m e)
    let ρ := fun e : ℝ => (m e).im/Real.pi
    ContinuousOn F (Ioo lo hi) ∧ ContinuousOn ρ (Ioo lo hi) ∧
    (∀ x ∈ Ioo lo hi, ∀ y ∈ Ioo lo hi, F y-F x = ∫ e in x..y, ρ e) ∧
    ∀ x ∈ Ioo lo hi, ∀ y ∈ Ioo lo hi, |ρ y-ρ x| ≤ (B/(b*Real.pi))*|y-x| := by
  intro F ρ
  have hρC : ContinuousOn ρ (Ioo lo hi) :=
    (Complex.continuous_im.comp_continuousOn hC).div_const Real.pi
  have hPos (e : ℝ) (he : e ∈ Ioo lo hi) : 0 < ((e : ℂ)+(s : ℂ)*m e).im := by
    rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
    exact mul_pos hs (hM e he).1
  have hDer (e : ℝ) (he : e ∈ Ioo lo hi) : HasDerivAt F (ρ e) e :=
    hasDerivAt_spectralMeasureFreeCDFAt_real μ he (isOpen_Ioo.mem_nhds he) hs (hC e he)
      (hPos e he) (fun x hx => (hM x hx).2)
  refine ⟨fun e he => (hDer e he).continuousAt.continuousWithinAt,hρC,?_,?_⟩
  · intro x hx y hy
    have hSub : uIcc x y ⊆ Ioo lo hi :=
      (convex_Ioo lo hi).ordConnected.uIcc_subset hx hy
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun e he => hDer e (hSub he)) ((hρC.mono hSub).intervalIntegrable)).symm
  · intro x hx y hy
    let I := Icc (min x y) (max x y)
    have hI : I ⊆ Ioo lo hi :=
      (convex_Ioo lo hi).ordConnected.uIcc_subset hx hy
    have hX : x ∈ I := ⟨min_le_left _ _,le_max_left _ _⟩
    have hY : y ∈ I := ⟨min_le_right _ _,le_max_right _ _⟩
    have hmLip := norm_spectralMeasure_fixed_height_sub_le_of_stability μ hX hY hs
      (le_refl (0 : ℝ)) hb (hC.mono hI)
      (fun e he => by simpa only [Complex.ofReal_zero,zero_mul,add_zero] using (hM e (hI he)).2)
      (fun e he => by simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hPos e (hI he))
      (fun e he => by simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hK e (hI he))
    have he : ρ y-ρ x = (m y-m x).im/Real.pi := by
      dsimp only [ρ]
      rw [Complex.sub_im,sub_div]
    rw [he,abs_div,abs_of_pos Real.pi_pos]
    exact (div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans hmLip)
      Real.pi_pos.le).trans_eq (by ring)

/-- A local cumulative density floor bounds every forward cumulative
increment on a closed radius where the exact density integrals hold. -/
theorem bulk_cumulative_growth_of_density_floor
    {F ρ : ℝ → ℝ} {a b c : ℝ} (hρ : ContinuousOn ρ (Icc a b))
    (hMass : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, F y-F x = ∫ e in x..y, ρ e)
    (hFloor : ∀ e ∈ Icc a b, c ≤ ρ e) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → c*(y-x) ≤ F y-F x := by
  intro x hx y hy hxy
  have hSub : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  have hInt := intervalIntegral.integral_mono_on (μ := volume) hxy
    (continuous_const.intervalIntegrable x y) ((hρ.mono hSub).intervalIntegrable)
    (fun e he => hFloor e (hSub (by simpa only [uIcc_of_le hxy] using he)))
  rw [hMass x hx y hy]
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm c] using hInt

end LevyProbe
