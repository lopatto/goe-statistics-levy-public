module

public import Gaussian.ShiftHelfferSmallStrip
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! In the flat near-axis strip, reflection combines the two kernel
values before taking their norm. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- When the vertical cutoff is flat on the strip, exact odd reflection
allows a bound on the paired difference of the kernel at the same tilt. -/
theorem norm_integral_helfferDbarTwice_mul_pairedSmallStrip_le
    {f χ K : ℝ → ℝ} {F : ℝ × ℝ → ℂ} {e ℓ : ℝ}
    (hf : ContDiff ℝ 2 f) (hℓ : 0 ≤ ℓ) (hℓe : ℓ < e)
    (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (hK : Measurable K) (hK₀ : ∀ x, 0 ≤ K x)
    (hL : Integrable (fun x => |deriv (deriv f) x| *K x))
    (hI : IntegrableOn (fun p : ℝ × ℝ => helfferDbarTwice f χ p.1 p.2*F p)
      {p : ℝ × ℝ | |p.2| ≤ ℓ})
    (hB : ∀ x y : ℝ, 0 < y → y ≤ ℓ → ‖(y : ℂ)*(F (x,y)-F (x,-y))‖ ≤ K x) :
    ‖∫ p in {p : ℝ × ℝ | |p.2| ≤ ℓ}, helfferDbarTwice f χ p.1 p.2*F p‖ ≤
      ℓ*∫ x, |deriv (deriv f) x| *K x := by
  let S := {p : ℝ × ℝ | |p.2| ≤ ℓ}
  let J (p : ℝ × ℝ) : ℝ × ℝ := (p.1,-p.2)
  let U (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2*F p
  let V (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2*F (J p)
  let Y (p : ℝ × ℝ) := (F p-F (J p))/2
  have hS : MeasurableSet S := measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const
  have hJ : MeasurePreserving J volume volume := by
    simp only [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg _)
  have hJs (p : ℝ × ℝ) : J p ∈ S ↔ p ∈ S := by simp only [J,S,mem_ofPred_eq,abs_neg]
  have hU : Integrable (S.indicator U) := integrable_indicator_iff hS |>.2 hI
  have hUmeas : AEStronglyMeasurable (S.indicator U) ((volume : Measure (ℝ × ℝ)).map J) := by
    rw [hJ.map_eq]
    exact hU.aestronglyMeasurable
  have hJInt : Integrable (fun p => S.indicator U (J p)) volume :=
    (hJ.integrable_comp (by rw [hJ.map_eq] at hUmeas; exact hUmeas)).2 hU
  have hJMap : (∫ p, S.indicator U (J p)) = ∫ p, S.indicator U p := by
    have h := integral_map hJ.measurable.aemeasurable hUmeas
    rw [hJ.map_eq] at h
    exact h.symm
  have hFlip : S.indicator V = fun p => -(S.indicator U (J p)) := by
    funext p
    by_cases hp : p ∈ S
    · have hy : |p.2| < e := (show |p.2| ≤ ℓ from hp).trans_lt hℓe
      have hy' : |-p.2| < e := by simpa only [abs_neg] using hy
      have h₁ := hflat p.2 (abs_lt.mp hy)
      have h₂ := hflat (-p.2) (abs_lt.mp hy')
      have h₃ := deriv_helfferCutoff_eq_zero hflat hy
      have h₄ := deriv_helfferCutoff_eq_zero hflat hy'
      rw [indicator_of_mem hp,indicator_of_mem ((hJs p).2 hp)]
      simp only [U,V,J,helfferDbarTwice,h₁,h₂,h₃,h₄,Complex.ofReal_one,Complex.ofReal_zero,
        Complex.ofReal_neg,mul_one,mul_zero,add_zero]
      ring
    · rw [indicator_of_notMem hp,indicator_of_notMem (mt (hJs p).1 hp),neg_zero]
  have hV : IntegrableOn V S := by
    apply (integrable_indicator_iff hS).1
    rw [hFlip]
    exact hJInt.neg
  have hVInt : (∫ p in S, V p) = -(∫ p in S, U p) := by
    rw [← integral_indicator hS,← integral_indicator hS,hFlip,integral_neg,hJMap]
  have hSame : (∫ p in S, helfferDbarTwice f χ p.1 p.2*Y p) = ∫ p in S, U p := by
    have hPt (p : ℝ × ℝ) : helfferDbarTwice f χ p.1 p.2*Y p = (U p-V p)/2 := by
      unfold Y U V
      ring
    simp_rw [hPt]
    rw [integral_div,integral_sub hI hV,hVInt]
    ring
  have hBound (p : ℝ × ℝ) (hp : |p.2| ≤ ℓ) : ‖(p.2 : ℂ)*Y p‖ ≤ K p.1/2 := by
    by_cases h0 : p.2 = 0
    · simpa only [h0,Complex.ofReal_zero,zero_mul,norm_zero] using div_nonneg (hK₀ p.1) (by norm_num : 0 ≤ (2:ℝ))
    have hEq : (p.2 : ℂ)*Y p = ((p.2 : ℂ)*(F p-F (J p)))/2 := by unfold Y; ring
    rw [hEq,norm_div,Complex.norm_ofNat]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rcases lt_or_gt_of_ne h0 with hn | hp₀
    · have h := hB p.1 (-p.2) (neg_pos.mpr hn) (by simpa only [abs_of_neg hn] using hp)
      rcases p with ⟨x,y⟩
      simp only [J,Complex.ofReal_neg,neg_neg] at h ⊢
      convert h using 2
      ring
    · exact (by simpa only [Prod.eta,J] using hB p.1 p.2 hp₀ (by simpa only [abs_of_pos hp₀] using hp))
  have hL₂ : Integrable (fun x => |deriv (deriv f) x| *(K x/2)) := by
    simpa only [← mul_div_assoc] using hL.div_const (2:ℝ)
  have h := norm_integral_helfferDbarTwice_mul_smallStrip_le (K := fun x => K x/2)
    (δ := fun _ => ℓ) (hK.div_const _) (fun x => div_nonneg (hK₀ x) (by norm_num))
    hf measurable_const (fun _ => hℓ) (fun _ => hℓe) hflat hL₂ hBound
  dsimp only at h
  rw [hSame] at h
  refine h.trans_eq ?_
  simp_rw [← mul_div_assoc]
  rw [integral_div,integral_const_mul]
  ring

end LevyProbe
