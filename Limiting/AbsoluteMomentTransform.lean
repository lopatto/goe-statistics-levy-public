module

public import Limiting.InverseMomentTransform
public import Limiting.StableRowLaplace
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-! Absolute inverse powers written as paired Gamma–Laplace transforms. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

theorem cpow_mul_conj_cpow_eq_abs_rpow {d : ℂ} (hd : 0 < d.re) (q : ℝ) :
    d ^ ((-(q / 2) : ℝ) : ℂ) * (conj d) ^ ((-(q / 2) : ℝ) : ℂ) = ((‖d‖ ^ (-q) : ℝ) : ℂ) := by
  have hSlit : d ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl hd)
  rw [Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi hSlit), Complex.conj_ofReal,
    Complex.mul_conj, ← Complex.sq_norm, Complex.norm_cpow_real, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg d)]
  have hPow : -(q / 2) * ((2 : ℕ) : ℝ) = -q := by norm_num
  rw [hPow]

/-- A paired Cartesian Gamma–Laplace formula for the absolute moment of a damped inverse.
The two positive integration variables are the real and imaginary parts of the angular argument. -/
theorem integral_abs_inversePower_eq_gammaPairLaplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → ℂ} (hD : Measurable D)
    {η q : ℝ} (hη : 0 < η) (hq : 0 < q) (hRe : ∀ᵐ x ∂μ, η ≤ (D x).re) :
    let ν := volume.restrict (Ioi (0 : ℝ))
    (∫ x, ((‖D x‖ ^ (-q) : ℝ) : ℂ) ∂μ) =
      ((Real.Gamma (q / 2) : ℂ) ^ 2)⁻¹ * ∫ t : ℝ × ℝ,
        ((t.1 ^ (q / 2 - 1) * t.2 ^ (q / 2 - 1) : ℝ) : ℂ) *
          ∫ x, Complex.exp (-(angularPairing (D x) ⟨t.1, t.2⟩)) ∂μ ∂ν.prod ν := by
  dsimp only
  let ν := volume.restrict (Ioi (0 : ℝ))
  let s := q / 2
  have hs : 0 < s := half_pos hq
  let B (t : ℝ) := t ^ (s - 1) * Real.exp (-(η * t))
  let f (d : ℂ) (t : ℝ) := ((t ^ (s - 1) : ℝ) : ℂ) * Complex.exp (-(d * (t : ℂ)))
  let F (x : Ω) (t : ℝ × ℝ) := f (D x) t.1 * f (conj (D x)) t.2
  have hB : Integrable B ν := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1)
      (by linarith) zero_lt_one hη
    simpa only [B, ν, IntegrableOn, Real.rpow_one, neg_mul] using h
  have hBound (d : ℂ) (hd : η ≤ d.re) (t : ℝ) (ht : 0 < t) : ‖f d t‖ ≤ B t := by
    unfold f B
    have htPow := Real.rpow_nonneg ht.le (s - 1)
    rw [norm_mul, Complex.norm_of_nonneg htPow, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hd ht.le))) htPow
  have hBProd : Integrable (fun t : ℝ × ℝ => B t.1 * B t.2) (ν.prod ν) := hB.mul_prod hB
  have hMeas : Measurable (uncurry F) := by unfold uncurry F f; fun_prop
  have hνae : ∀ᵐ t : ℝ × ℝ ∂ν.prod ν, 0 < t.1 ∧ 0 < t.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
      ((ae_restrict_mem measurableSet_Ioi).mono fun a ha =>
        (ae_restrict_mem measurableSet_Ioi).mono fun b hb => ⟨ha, hb⟩)
  have hF : Integrable (uncurry F) (μ.prod (ν.prod ν)) := by
    refine (hBProd.comp_snd μ).mono' hMeas.aestronglyMeasurable ?_
    have hMeasSet : MeasurableSet {v : Ω × (ℝ × ℝ) | η ≤ (D v.1).re ∧ 0 < v.2.1 ∧ 0 < v.2.2} :=
      (measurableSet_Ici.preimage ((Complex.measurable_re.comp hD).comp measurable_fst)).inter
        ((measurableSet_Ioi.prod measurableSet_Ioi).preimage measurable_snd)
    have hAE : ∀ᵐ v ∂μ.prod (ν.prod ν), η ≤ (D v.1).re ∧ 0 < v.2.1 ∧ 0 < v.2.2 :=
      (Measure.ae_prod_iff_ae_ae hMeasSet).mpr (hRe.mono fun x hx => hνae.mono fun t ht => ⟨hx, ht⟩)
    filter_upwards [hAE] with v hv
    change ‖F v.1 v.2‖ ≤ B v.2.1 * B v.2.2
    unfold F
    rw [norm_mul]
    have hC : η ≤ (conj (D v.1)).re := by simpa using hv.1
    exact mul_le_mul (hBound _ hv.1 _ hv.2.1) (hBound _ hC _ hv.2.2) (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hv.2.1.le _) (Real.exp_pos _).le)
  have hGamma (d : ℂ) (hd : 0 < d.re) :
      (∫ t, f d t ∂ν) = (Real.Gamma s : ℂ) * d ^ ((-s : ℝ) : ℂ) := by
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos
      (s := (s : ℂ)) (z := d) (by simpa using hs) hd
    rw [Complex.Gamma_ofReal, ← Complex.ofReal_neg] at h
    rw [← h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hsc : (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) := by push_cast; rfl
    simp only [f, hsc, Complex.ofReal_cpow ht.le]
  let c : ℂ := Real.Gamma s
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hs).ne'
  have hFΓ (x : Ω) (hx : η ≤ (D x).re) :
      (∫ t, F x t ∂ν.prod ν) = c ^ 2 * ((‖D x‖ ^ (-q) : ℝ) : ℂ) := by
    have hxR := hη.trans_le hx
    have hxC : 0 < (conj (D x)).re := by simpa using hxR
    unfold F
    rw [integral_prod_mul, hGamma _ hxR, hGamma _ hxC]
    calc
      _ = c ^ 2 * (D x ^ ((-s : ℝ) : ℂ) * (conj (D x)) ^ ((-s : ℝ) : ℂ)) := by ring
      _ = _ := by rw [cpow_mul_conj_cpow_eq_abs_rpow hxR q]
  calc
    (∫ x, ((‖D x‖ ^ (-q) : ℝ) : ℂ) ∂μ) = (c ^ 2)⁻¹ * ∫ x, ∫ t, F x t ∂ν.prod ν ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hRe] with x hx
      rw [hFΓ x hx, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul]
    _ = (c ^ 2)⁻¹ * ∫ t, ∫ x, F x t ∂μ ∂ν.prod ν := by rw [integral_integral_swap hF]
    _ = _ := by
      congr 1
      have hPair (x : Ω) (t : ℝ × ℝ) : F x t =
          ((t.1 ^ (s - 1) * t.2 ^ (s - 1) : ℝ) : ℂ) *
            Complex.exp (-(angularPairing (D x) ⟨t.1, t.2⟩)) := by
        unfold F f angularPairing
        rw [Complex.ofReal_mul]
        change _ = _ * Complex.exp (-(D x * (t.1 : ℂ) + conj (D x) * (t.2 : ℂ)))
        rw [neg_add, Complex.exp_add]
        ring
      simp_rw [hPair, integral_const_mul]
      rfl

end LevyProbe
