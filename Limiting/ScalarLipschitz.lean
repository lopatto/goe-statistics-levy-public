module

public import Limiting.SectorGeometry
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The scalar Lipschitz estimate uses a real-axis cutoff and integration by parts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

private def laplaceAmplitude (p r : ℝ) (b : ℂ) (t : ℝ) : ℂ :=
  (↑(t ^ r : ℝ) : ℂ) * Complex.exp (-b * ↑(t ^ p : ℝ))

private def laplaceAmplitudeFirst (p r : ℝ) (b : ℂ) (t : ℝ) : ℂ :=
  (r : ℂ) * laplaceAmplitude p (r - 1) b t -
    (p : ℂ) * (b * laplaceAmplitude p (r - 1 + p) b t)

private def laplaceAmplitudeSecond (p r : ℝ) (b : ℂ) (t : ℝ) : ℂ :=
  (↑(r * (r - 1)) : ℂ) * laplaceAmplitude p (r - 2) b t -
    (↑(p * (2 * r + p - 1)) : ℂ) * (b * laplaceAmplitude p (r - 2 + p) b t) +
    (↑(p ^ 2) : ℂ) * (b ^ 2 * laplaceAmplitude p (r - 2 + 2 * p) b t)

private theorem hasDerivAt_laplaceAmplitude (p r : ℝ) (b : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (laplaceAmplitude p r b) (laplaceAmplitudeFirst p r b t) t := by
  have hPower (q : ℝ) := (Real.hasDerivAt_rpow_const (p := q) (x := t) (Or.inl ht.ne')).ofReal_comp
  have hexp := ((hPower p).const_mul (-b)).cexp
  convert (hPower r).mul hexp using 1
  · rfl
  · simp only [laplaceAmplitudeFirst, laplaceAmplitude, Complex.ofReal_mul]
    rw [show r - 1 + p = r + (p - 1) by ring, Real.rpow_add ht, Complex.ofReal_mul]
    ring

private theorem hasDerivAt_laplaceAmplitudeFirst (p r : ℝ) (b : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (laplaceAmplitudeFirst p r b) (laplaceAmplitudeSecond p r b t) t := by
  have h₁ := (hasDerivAt_laplaceAmplitude p (r - 1) b ht).const_mul (r : ℂ)
  have h₂ := ((hasDerivAt_laplaceAmplitude p (r - 1 + p) b ht).const_mul b).const_mul (p : ℂ)
  convert h₁.sub h₂ using 1
  · rfl
  · simp only [laplaceAmplitudeFirst, laplaceAmplitudeSecond]
    have e₀ : r - 1 - 1 = r - 2 := by ring
    have e₁ : r - 1 + p - 1 = r - 2 + p := by ring
    rw [e₀, e₁, show r - 2 + p + p = r - 2 + 2 * p by ring]
    push_cast
    ring

private theorem norm_laplaceAmplitude_monomial {p q K : ℝ} {b : ℂ}
    (hK : 0 ≤ K) (hb₀ : 0 ≤ b.re) (hb : ‖b‖ ≤ K * b.re)
    (j : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖b ^ j * laplaceAmplitude p (q + j * p) b t‖ ≤
      (K ^ j * (j.factorial : ℝ)) * t ^ q := by
  let x := b.re * t ^ p
  have hp₀ : 0 ≤ t ^ p := Real.rpow_nonneg ht.le _
  have hq₀ : 0 ≤ t ^ q := Real.rpow_nonneg ht.le _
  have hx : 0 ≤ x := mul_nonneg hb₀ hp₀
  have hm : ‖b‖ * t ^ p ≤ K * x := by
    simpa [x, mul_assoc] using mul_le_mul_of_nonneg_right hb hp₀
  have hExp : ‖Complex.exp (-b * ↑(t ^ p : ℝ))‖ = Real.exp (-x) := by
    rw [Complex.norm_exp]
    simp [x, Complex.mul_re]
  have hExpBound : x ^ j * Real.exp (-x) ≤ (j.factorial : ℝ) := by
    have hfac : 0 < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have h := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp x hx j)
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos x)).2 (by simpa [mul_comm] using h)
  calc
    ‖b ^ j * laplaceAmplitude p (q + j * p) b t‖ =
        t ^ q * ((‖b‖ * t ^ p) ^ j * Real.exp (-x)) := by
      rw [laplaceAmplitude, norm_mul, norm_pow, norm_mul, hExp,
        Complex.norm_of_nonneg (Real.rpow_nonneg ht.le _), Real.rpow_add ht,
        mul_comm (j : ℝ) p, Real.rpow_mul_natCast ht.le, mul_pow]
      ring
    _ ≤ t ^ q * ((K * x) ^ j * Real.exp (-x)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hp₀) hm _)
          (Real.exp_pos _).le) hq₀
    _ = (K ^ j * (x ^ j * Real.exp (-x))) * t ^ q := by rw [mul_pow]; ring
    _ ≤ (K ^ j * (j.factorial : ℝ)) * t ^ q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExpBound (pow_nonneg hK _)) hq₀

private theorem norm_laplaceAmplitude_le {p r K : ℝ} {b : ℂ}
    (hK : 0 ≤ K) (hb₀ : 0 ≤ b.re) (hb : ‖b‖ ≤ K * b.re)
    {t : ℝ} (ht : 0 < t) :
    ‖laplaceAmplitude p r b t‖ ≤ t ^ r := by
  simpa using norm_laplaceAmplitude_monomial (p := p) (q := r) hK hb₀ hb 0 ht

private theorem norm_laplaceAmplitudeFirst_le {p r K : ℝ} {b : ℂ}
    (hK : 0 ≤ K) (hb₀ : 0 ≤ b.re) (hb : ‖b‖ ≤ K * b.re)
    {t : ℝ} (ht : 0 < t) :
    ‖laplaceAmplitudeFirst p r b t‖ ≤ (|r| + |p| * K) * t ^ (r - 1) := by
  have h₀ := norm_laplaceAmplitude_le (p := p) (r := r - 1) hK hb₀ hb ht
  have h₁ : ‖b * laplaceAmplitude p (r - 1 + p) b t‖ ≤ K * t ^ (r - 1) := by
    simpa using norm_laplaceAmplitude_monomial (p := p) (q := r - 1) hK hb₀ hb 1 ht
  unfold laplaceAmplitudeFirst
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at *
  calc
    _ ≤ |r| * t ^ (r - 1) + |p| * (K * t ^ (r - 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ (abs_nonneg r))
        (mul_le_mul_of_nonneg_left h₁ (abs_nonneg p))
    _ = _ := by ring

private theorem norm_laplaceAmplitudeSecond_le {p r K : ℝ} {b : ℂ}
    (hK : 0 ≤ K) (hb₀ : 0 ≤ b.re) (hb : ‖b‖ ≤ K * b.re)
    {t : ℝ} (ht : 0 < t) :
    ‖laplaceAmplitudeSecond p r b t‖ ≤
      (|r| * |r - 1| + |p| * |2 * r + p - 1| * K + |p ^ 2| * (K ^ 2 * 2)) * t ^ (r - 2) := by
  have h₀ := norm_laplaceAmplitude_le (p := p) (r := r - 2) hK hb₀ hb ht
  have h₁ : ‖b * laplaceAmplitude p (r - 2 + p) b t‖ ≤ K * t ^ (r - 2) := by
    simpa using norm_laplaceAmplitude_monomial (p := p) (q := r - 2) hK hb₀ hb 1 ht
  have h₂ : ‖b ^ 2 * laplaceAmplitude p (r - 2 + 2 * p) b t‖ ≤
      (K ^ 2 * 2) * t ^ (r - 2) := by
    simpa using norm_laplaceAmplitude_monomial (p := p) (q := r - 2) hK hb₀ hb 2 ht
  unfold laplaceAmplitudeSecond
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at *
  calc
    _ ≤ (|r| * |r - 1| * t ^ (r - 2) + |p| * |2 * r + p - 1| * (K * t ^ (r - 2))) +
          |p ^ 2| * ((K ^ 2 * 2) * t ^ (r - 2)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (abs_nonneg _) (abs_nonneg _)))) (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
    _ = _ := by ring

private theorem sector_norm_le {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) {w : ℂ}
    (hw : sector p w) : ‖w‖ ≤ (1 + Real.tan (Real.pi * p / 2)) * w.re := by
  obtain ⟨hre, him⟩ := (sector_iff_abs_im_le hp hp₁ w).mp hw
  calc
    ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    _ ≤ (1 + Real.tan (Real.pi * p / 2)) * w.re := by
      rw [abs_of_nonneg hre, add_mul, one_mul]
      exact add_le_add le_rfl him

private theorem tan_sectorAngle_nonneg {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    0 ≤ Real.tan (Real.pi * p / 2) :=
  Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) (by nlinarith [Real.pi_pos])

attribute [local fun_prop] measurable_rpow_const

/-- The oscillatory moment gains a power of the full spectral modulus uniformly on the sector. -/
theorem norm_laplaceMoment_le_rpow {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : 0 ≤ r) (hr₁ : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z w : ℂ}, 0 < z.im → sector p w →
      ‖laplaceMoment p r z w‖ ≤ C * ‖z‖ ^ (-(r + 1)) := by
  let K := 1 + Real.tan (Real.pi * p / 2)
  let C₁ := |r| + |p| * K
  let C₂ := |r| * |r - 1| + |p| * |2 * r + p - 1| * K + |p ^ 2| * (K ^ 2 * 2)
  have hK : 0 ≤ K := by dsimp [K]; linarith [tan_sectorAngle_nonneg hp hp₁]
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  refine ⟨1 + (1 + C₁ + C₂ / (1 - r)), by positivity, ?_⟩
  intro z w hz hw
  let a := -(Complex.I * z)
  let b := (Real.Gamma (1 - p) : ℂ) * w
  let T := ‖z‖⁻¹
  let H := laplaceAmplitude p r b
  let H₁ := laplaceAmplitudeFirst p r b
  let H₂ := laplaceAmplitudeSecond p r b
  let v (t : ℝ) := Complex.exp (-a * (t : ℂ))
  -- Differentiating this product combines the two integrations by parts.
  let U (t : ℝ) := (H₁ t + a * H t) * v t
  have hre : a.re = z.im := by simp [a, Complex.mul_re]
  have ha : ‖a‖ = ‖z‖ := by simp [a]
  have hz₀ : z ≠ 0 := fun h => by simp [h] at hz
  have hR : 0 < ‖z‖ := norm_pos_iff.mpr hz₀
  have hT : 0 < T := inv_pos.mpr hR
  have hΓ : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  have hwr := sector_re_nonneg hp₁.le hw
  have hbr : 0 ≤ b.re := by
    simpa [b, Complex.mul_re] using mul_nonneg hΓ.le hwr
  have hb : ‖b‖ ≤ K * b.re := by
    have h := mul_le_mul_of_nonneg_left (sector_norm_le hp hp₁ hw) hΓ.le
    simpa [b, K, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΓ.le, Complex.mul_re, mul_left_comm] using h
  have hH (t : ℝ) (ht : 0 < t) : ‖H t‖ ≤ t ^ r :=
    norm_laplaceAmplitude_le hK hbr hb ht
  have hH₁ (t : ℝ) (ht : 0 < t) : ‖H₁ t‖ ≤ C₁ * t ^ (r - 1) :=
    norm_laplaceAmplitudeFirst_le hK hbr hb ht
  have hH₂ (t : ℝ) (ht : 0 < t) : ‖H₂ t‖ ≤ C₂ * t ^ (r - 2) :=
    norm_laplaceAmplitudeSecond_le hK hbr hb ht
  have hv (t : ℝ) : ‖v t‖ = Real.exp (-z.im * t) := by
    rw [show v t = Complex.exp (-a * (t : ℂ)) from rfl, Complex.norm_exp]
    simp [Complex.mul_re, hre]
  have hv₁ (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ ≤ 1 := by
    rw [hv, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hIntegrand (t : ℝ) : H t * v t =
      ((t ^ r : ℝ) : ℂ) * laplaceIntegrand p z w t := by
    let P : ℂ := ↑(Real.Gamma (1 - p) * t ^ p)
    change ((t ^ r : ℝ) : ℂ) * Complex.exp (-b * ↑(t ^ p : ℝ)) * v t =
      ((t ^ r : ℝ) : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * z) * Complex.exp (-P * w))
    have hPhase : v t = Complex.exp (Complex.I * (t : ℂ) * z) := by
      unfold v
      congr 1
      dsimp [a]
      ring
    have hAmplitude : -b * ↑(t ^ p : ℝ) = -P * w := by
      dsimp [b, P]
      push_cast
      ring
    rw [hPhase, hAmplitude]
    ring
  have hi : IntegrableOn (fun t => H t * v t) (Ioi (0 : ℝ)) := by
    simp_rw [hIntegrand]
    exact integrableOn_laplaceMoment hp hp₁ (by linarith) hz.le hwr (.inl hz)
  have hTail : IntegrableOn (fun t => H t * v t) (Ioi T) := hi.mono_set (Ioi_subset_Ioi hT.le)
  have hDom : IntegrableOn (fun t : ℝ => C₂ * t ^ (r - 2)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (a := r - 2) (by linarith) hT).const_mul C₂
  have h₀₂ (t : ℝ) (ht : 0 < t) : ‖H₂ t * v t‖ ≤ C₂ * t ^ (r - 2) := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (hH₂ t ht) (norm_nonneg _)).trans ?_
    simpa using mul_le_mul_of_nonneg_left (hv₁ t ht.le)
      (mul_nonneg hC₂ (Real.rpow_nonneg ht.le _))
  have h₂i : IntegrableOn (fun t => H₂ t * v t) (Ioi T) := by
    refine hDom.mono' ((show Measurable (fun t => H₂ t * v t) by
      unfold H₂ laplaceAmplitudeSecond laplaceAmplitude v
      fun_prop).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h₀₂ t (hT.trans ht)
  have hDU (t : ℝ) (ht : t ∈ Ici T) :
      HasDerivAt U (H₂ t * v t - a ^ 2 * (H t * v t)) t := by
    have ht₀ := hT.trans_le ht
    have hv' : HasDerivAt v (-a * v t) t := by
      have hd := ((hasDerivAt_id t).ofReal_comp.const_mul (-a)).cexp
      convert hd using 1 <;> simp [v, mul_comm]
    have h := ((hasDerivAt_laplaceAmplitudeFirst p r b ht₀).add
      ((hasDerivAt_laplaceAmplitude p r b ht₀).const_mul a)).mul hv'
    convert h using 1
    simp only [H₂, H, Pi.add_apply]
    ring
  have hUlim : Tendsto U atTop (𝓝 0) := by
    have h₁lim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r - 1) z.im hz).const_mul C₁
    have h₀lim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r z.im hz).const_mul ‖a‖
    have hLim := h₁lim.add h₀lim
    simp only [mul_zero, add_zero] at hLim
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [show ‖U t‖ = ‖H₁ t + a * H t‖ * ‖v t‖ by simp [U], hv]
    have hNorm : ‖a * H t‖ ≤ ‖a‖ * t ^ r := by
      simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hH t ht) (norm_nonneg a)
    have h := (norm_add_le (H₁ t) (a * H t)).trans (add_le_add (hH₁ t ht) hNorm)
    exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans_eq (by ring)
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto' hDU
    (h₂i.sub (hTail.const_mul (a ^ 2))) hUlim
  rw [integral_sub h₂i (hTail.const_mul (a ^ 2)), integral_const_mul, zero_sub] at hF
  have hEq : a ^ 2 * (∫ t in Ioi T, H t * v t) = (∫ t in Ioi T, H₂ t * v t) + U T := by
    linear_combination -hF
  have hTail₂ : ‖∫ t in Ioi T, H₂ t * v t‖ ≤ C₂ * T ^ (r - 1) / (1 - r) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ t in Ioi T, C₂ * t ^ (r - 2) := by
        refine integral_mono_ae h₂i.norm hDom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact h₀₂ t (hT.trans ht)
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hT,
          show r - 2 + 1 = r - 1 by ring]
        have hden : r - 1 ≠ 0 := sub_ne_zero.mpr hr₁.ne
        field_simp [hden, h1r.ne']
        ring
  have hUT : ‖U T‖ ≤ C₁ * T ^ (r - 1) + ‖a‖ * T ^ r := by
    rw [show ‖U T‖ = ‖H₁ T + a * H T‖ * ‖v T‖ by simp [U]]
    refine (mul_le_mul_of_nonneg_left (hv₁ T hT.le) (norm_nonneg _)).trans ?_
    rw [mul_one]
    refine (norm_add_le _ _).trans (add_le_add (hH₁ T hT) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hH T hT) (norm_nonneg _)
  have hTailBound : ‖∫ t in Ioi T, H t * v t‖ ≤
      (1 + C₁ + C₂ / (1 - r)) * T ^ (r + 1) := by
    have h := congrArg norm hEq
    rw [norm_mul, norm_pow, ha] at h
    have h₃ := h.trans_le ((norm_add_le _ _).trans (add_le_add hTail₂ hUT))
    have hpow (x : ℝ) : T ^ (x + 1) = T ^ x * T := Real.rpow_add_one hT.ne' x
    have hRT : ‖z‖ * T = 1 := mul_inv_cancel₀ hR.ne'
    have hrpow : T ^ r = T ^ (r - 1) * T := by
      simpa only [sub_add_cancel] using hpow (r - 1)
    have h₄ : ‖z‖ ^ 2 * ((1 + C₁ + C₂ / (1 - r)) * T ^ (r + 1)) =
      C₂ * T ^ (r - 1) / (1 - r) + (C₁ * T ^ (r - 1) + ‖a‖ * T ^ r) := by
      rw [hpow, hrpow, ha]
      calc
        _ = (1 + C₁ + C₂ / (1 - r)) * T ^ (r - 1) * (‖z‖ * T) ^ 2 := by ring
        _ = _ := by rw [show ‖z‖ * (T ^ (r - 1) * T) = T ^ (r - 1) * (‖z‖ * T) by ring, hRT]; ring
    exact (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hR)).mp (h₃.trans_eq h₄.symm)
  have hHead : ‖∫ t in 0..T, H t * v t‖ ≤ T ^ (r + 1) := by
    rw [Real.rpow_add_one hT.ne']
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (C := T ^ r) (f := fun t => H t * v t) (by
        rw [uIoc_of_le hT.le]
        intro t ht
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_right (hH t ht.1) (norm_nonneg _)).trans ?_
        exact (mul_le_mul_of_nonneg_left (hv₁ t ht.1.le)
          (Real.rpow_nonneg ht.1.le _)).trans (by
            rw [mul_one]
            exact Real.rpow_le_rpow ht.1.le ht.2 hr))
    simpa [abs_of_nonneg hT.le, mul_comm] using h
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi hTail
  rw [show laplaceMoment p r z w = ∫ t in Ioi (0 : ℝ), H t * v t by
    simp [laplaceMoment, hIntegrand], ← hsplit]
  calc
    _ ≤ T ^ (r + 1) + (1 + C₁ + C₂ / (1 - r)) * T ^ (r + 1) :=
      (norm_add_le _ _).trans (add_le_add hHead hTailBound)
    _ = _ := by
      rw [show T ^ (r + 1) = ‖z‖ ^ (-(r + 1)) by
        dsimp only [T]
        rw [Real.inv_rpow hR.le, Real.rpow_neg hR.le]]
      ring

private theorem norm_laplaceMoment_sub_le {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : -1 < r) (h₀ : 0 ≤ r + p) (h₁ : r + p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z u w : ℂ}, 0 < z.im → sector p u → sector p w →
      ‖laplaceMoment p r z u - laplaceMoment p r z w‖ ≤
        C * ‖z‖ ^ (-(r + p + 1)) * ‖u - w‖ := by
  obtain ⟨B, hB, hmoment⟩ := norm_laplaceMoment_le_rpow hp hp₁ h₀ h₁
  let c := Real.Gamma (1 - p)
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨c * B, mul_pos hc hB, ?_⟩
  intro z u w hz hsu hsw
  let S := {v : ℂ | sector p v} ∩ {v : ℂ | 0 < v.re}
  let d := c * B * ‖z‖ ^ (-(r + p + 1))
  have hconv : Convex ℝ S := (convex_sector hp hp₁).inter (convex_halfSpace_re_gt 0)
  have hder (v : ℂ) (hv : v ∈ S) :
      HasDerivWithinAt (laplaceMoment p r z)
        (-(c : ℂ) * laplaceMoment p (r + p) z v) S v :=
    (hasDerivAt_laplaceMoment_w_of_nonneg hp hp₁ hr hz.le hv.2).hasDerivWithinAt
  have hnorm (v : ℂ) (hv : v ∈ S) :
      ‖-(c : ℂ) * laplaceMoment p (r + p) z v‖ ≤ d := by
    rw [norm_mul, norm_neg, Complex.norm_of_nonneg hc.le]
    simpa only [d, mul_assoc] using mul_le_mul_of_nonneg_left (hmoment hz hv.1) hc.le
  -- Shifting both endpoints keeps their difference and moves the vertex into the right half-plane.
  have hShift (v : ℂ) (hv : sector p v) (e : ℝ) (he : 0 < e) : v + (e : ℂ) ∈ S := by
    obtain ⟨hvr, hvi⟩ := (sector_iff_abs_im_le hp hp₁ v).mp hv
    refine ⟨(sector_iff_abs_im_le hp hp₁ _).mpr ⟨?_, ?_⟩, ?_⟩
    · simpa only [Complex.add_re, Complex.ofReal_re] using (add_pos_of_nonneg_of_pos hvr he).le
    · simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_re, Complex.ofReal_re]
      exact hvi.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le)
        (tan_sectorAngle_nonneg hp hp₁))
    · change 0 < (v + (e : ℂ)).re
      simpa only [Complex.add_re, Complex.ofReal_re] using add_pos_of_nonneg_of_pos hvr he
  have hclose : ContinuousOn (laplaceMoment p r z) {v : ℂ | 0 ≤ v.re} :=
    (continuousOn_laplaceMoment hp hp₁ hr hz.le le_rfl (.inl hz)).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hv => ⟨le_rfl, hv⟩)
  have hlim (v : ℂ) (hv : sector p v) :
      Tendsto (fun e : ℝ => laplaceMoment p r z (v + (e : ℂ))) (𝓝[>] 0)
        (𝓝 (laplaceMoment p r z v)) := by
    apply (hclose v (sector_re_nonneg hp₁.le hv)).tendsto.comp
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h : Continuous (fun e : ℝ => v + (e : ℂ)) := by fun_prop
      simpa using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact (hShift v hv e he).2.le
  refine le_of_tendsto ((hlim u hsu).sub (hlim w hsw)).norm ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hnorm hconv (hShift w hsw e he) (hShift u hsu e he)
  simpa only [add_sub_add_right_eq_sub, d] using h

/-- The two scalar maps are globally Lipschitz on the manuscript's sector,
with the exact powers of the full spectral modulus from the mapping lemma. -/
theorem scalarMapping_lipschitz {α : ℝ} (hα : 1 < α) (hα₂ : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z u w : ℂ}, 0 < z.im → sector (α / 2) u → sector (α / 2) w →
      ‖phi α z u - phi α z w‖ ≤ C * ‖z‖ ^ (-α) * ‖u - w‖ ∧
      ‖psi α z u - psi α z w‖ ≤ C * ‖z‖ ^ (-1 - α / 2) * ‖u - w‖ := by
  let p := α / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  have hp₂ : 1 / 2 < p := by dsimp [p]; linarith
  obtain ⟨A, hA, hphi⟩ := norm_laplaceMoment_sub_le (r := p - 1) hp hp₁ (by linarith)
    (by linarith) (by linarith)
  obtain ⟨B, hB, hpsi⟩ := norm_laplaceMoment_sub_le (r := 0) hp hp₁ (by norm_num)
    (by linarith) (by linarith)
  have hΓ : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  refine ⟨A / Real.Gamma p + B, by positivity, ?_⟩
  intro z u w hz hu hw
  constructor
  · rw [phi_eq_laplaceMoment, phi_eq_laplaceMoment, ← sub_div, norm_div,
      Complex.norm_of_nonneg hΓ.le]
    have hh := hphi hz hu hw
    rw [show -(p - 1 + p + 1) = -α by dsimp [p]; ring] at hh
    calc
      _ ≤ A * ‖z‖ ^ (-α) * ‖u - w‖ / Real.Gamma p := div_le_div_of_nonneg_right hh hΓ.le
      _ = (A / Real.Gamma p) * ‖z‖ ^ (-α) * ‖u - w‖ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hB.le
  · rw [psi_eq_laplaceMoment, psi_eq_laplaceMoment]
    have hh := hpsi hz hu hw
    rw [show -(0 + p + 1) = -1 - α / 2 by dsimp [p]; ring] at hh
    refine hh.trans ?_
    gcongr
    exact le_add_of_nonneg_left (div_nonneg hA.le hΓ.le)

end LevyProbe
