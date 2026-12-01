module

public import Gaussian.DeformedShiftT2OffRealEnvelope
public import Gaussian.ShiftVeryHighVerticalCutoff

/-! Below the fixed upper contour the outgoing horizontal coordinate
lies on the distant cutoff of the physical primitive. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace LevyProbe

theorem norm_integral_deformedShiftT2_inner_low_exterior_le
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {W : UpperEntries n → ℂ} (hWI : Integrable W μ)
    {f : ℝ → ℝ} (hf : Integrable (deriv (deriv f)))
    {X : Set ℝ} (hX : MeasurableSet X) {ε h R B : ℝ} (hε : 0 < ε) (hεh : ε ≤ h) (hhR : h < R)
    (hB : (∫ x in X, |deriv (deriv f) x|) ≤ B/R) :
    let χ := scaledShiftCutoff R
    let Y : Set ℝ := {y | ε ≤ |y| ∧ |y| ≤ h}
    let F := deformedShiftComplexDeletionCovariance μ i W
    ‖∫ p in X ×ˢ Y, helfferDbarTwice f χ p.1 p.2*F ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖ ≤
      (8*h*B/R)*(∫ w, ‖W w‖ ∂μ) := by
  intro χ Y F
  let L := ∫ w, ‖W w‖ ∂μ
  let d := deriv (deriv f)
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hh : 0 < h := hε.trans_le hεh
  have hR : 0 < R := hh.trans hhR
  have hY : MeasurableSet Y := (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)
  have hSub : Y ⊆ Icc (-h) h := fun _ hy => abs_le.mp hy.2
  have hYf : volume Y < ⊤ := (measure_mono hSub).trans_lt
    ((isCompact_Icc : IsCompact (Icc (-h) h)).measure_lt_top)
  have hYvol : volume.real Y ≤ 2*h := by
    refine (measureReal_mono hSub (isCompact_Icc : IsCompact (Icc (-h) h)).measure_lt_top.ne).trans_eq ?_
    rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith only [hh])]
    ring
  have hEnv : IntegrableOn (fun p : ℝ × ℝ => (4*L*|d p.1|)*(1:ℝ)) (X ×ˢ Y) := by
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
    exact (hf.abs.const_mul (4*L)).integrableOn.mul_prod (integrableOn_const hYf.ne)
  change ‖∫ p in X ×ˢ Y, helfferDbarTwice f χ p.1 p.2*F (z p)‖ ≤ _
  calc
    _ ≤ ∫ p in X ×ˢ Y, (4*L*|d p.1|)*(1:ℝ) := by
      apply norm_integral_le_of_norm_le hEnv
      filter_upwards [ae_restrict_mem (hX.prod hY)] with p hp
      have hp' : ε ≤ |p.2| ∧ |p.2| ≤ h := hp.2
      have hp₀ : p.2 ≠ 0 := abs_pos.mp (hε.trans_le hp'.1)
      have hZ : (z p).im=p.2 := by simp [z,Complex.mul_im]
      have hA : helfferDbarTwice f χ p.1 p.2 = Complex.I*(p.2:ℂ)*(d p.1:ℂ) := by
        have h₀ : χ p.2 = 1 := scaledShiftCutoff_eq_one hR (hp'.2.trans hhR.le)
        have h₁ : deriv χ p.2=0 := (eventuallyEq_one_scaledShiftCutoff hR (hp'.2.trans_lt hhR)
          ).deriv_eq.trans (deriv_const _ _)
        simp [helfferDbarTwice,h₀,h₁,d]
      have hBound := norm_deformedShiftComplexDeletionCovariance_le_rank_integrable i hWI
        (z:=z p) (by rw [hZ]; exact hp₀)
      rw [hZ] at hBound
      change ‖F (z p)‖ ≤ (4/|p.2|)*L at hBound
      rw [hA,norm_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,one_mul,mul_one]
      refine (mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq ?_
      field_simp [(abs_pos.mpr hp₀).ne']
    _ = (4*L*(∫ x in X, |d x|))*volume.real Y := by
      rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun x : ℝ => 4*L*|d x|) (fun _ : ℝ => (1:ℝ))]
      rw [integral_const_mul,setIntegral_const,smul_eq_mul,mul_one]
    _ ≤ (4*L*(B/R))*(2*h) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) hYvol
        (measureReal_nonneg) (by
          have hb := (integral_nonneg fun _ => abs_nonneg _ : 0 ≤ ∫ x in X, |d x|).trans hB
          positivity)
    _ = _ := by unfold L; ring

end LevyProbe
