module

public import Gaussian.ShiftHelfferPositiveSplit
public import Gaussian.ShiftHelfferReflectedStrip
public import Gaussian.ShiftHelfferSmallStrip
public import Gaussian.DeformedShiftDeletionReflection

/-! The three contour bounds are shared by bounded and square-normalized
real phase tilts. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval ComplexConjugate

namespace LevyProbe

/-- The whole-plane contour uses the global reciprocal-height cap below
the native floor, the native Ward envelope, and the distant cutoff tails. -/
theorem norm_integral_helfferDbarTwice_mul_three_strips_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f)
    {a b c d r q h H e : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hr : 0 < r) (hrq : r ≤ q) (hqh : q ≤ h) (hhH : h ≤ H) (hhe : h < e)
    (hfSupp : tsupport f ⊆ Icc a b) (hχSupp : tsupport χ ⊆ Icc (-H) H)
    (hfa : deriv f a = 0) (hfb : deriv f b = 0)
    (hfc : deriv f c = 0) (hfd : deriv f d = 0)
    (hχ₁ : ∀ y ∈ Ioo (-e) e, χ y = 1) (heven : ∀ y, χ (-y) = χ y)
    (hχrange : ∀ y, |χ y| ≤ 1)
    {K : ℂ → ℂ} (hK : DifferentiableOn ℂ K {z : ℂ | z.im ≠ 0})
    (hReflect : ∀ z : ℂ, z.im ≠ 0 → K (conj z) = conj (K z))
    (hI : Integrable (fun p : ℝ × ℝ => helfferDbarTwice f χ p.1 p.2*K ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I)))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hRank : ∀ z : ℂ, z.im ≠ 0 → ‖K z‖ ≤ B/|z.im|)
    (hEnvelope : ∀ z : ℂ, z.re ∈ Icc a b → |z.im| ∈ Icc r H →
      (z.re ∈ Icc c d ∨ h ≤ |z.im|) → ‖K z‖ ≤ Real.sqrt (C/|z.im|^3)) :
    let F (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2*K ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I)
    let L₂ := ∫ x, |deriv (deriv f) x|
    let U := (∫ x in c..d, |deriv (deriv f) x|)*(2*Real.sqrt C*Real.sqrt q) +
      (∫ x in c..d, |deriv f x|)*(4*Real.sqrt C/Real.sqrt q) +
      ((∫ x in a..c, |deriv (deriv f) x|)+(∫ x in d..b, |deriv (deriv f) x|))*(B*(h-r)) +
      (∫ x in a..b, |deriv f x|)*(4*Real.sqrt C/Real.sqrt h) +
      (∫ x in a..b, |f x|)*(∫ y in h..H, |deriv χ y| * Real.sqrt (C/y^3))
    ‖∫ p, F p‖ ≤ 2*B*r*L₂+2*U := by
  intro F L₂ U
  have hab := hac.trans (hcd.trans hdb)
  have hrh := hrq.trans hqh
  have hrH := hrh.trans hhH
  have hre := hrh.trans_lt hhe
  let z (x y : ℝ) := (x : ℂ)+(y : ℂ)*Complex.I
  have hzR (x y : ℝ) : (z x y).re = x := by simp [z,Complex.mul_re]
  have hzI (x y : ℝ) : (z x y).im = y := by simp [z,Complex.mul_im]
  have hKb (x : ℝ) {y : ℝ} (hy : y ≠ 0) : ‖K (z x y)‖ ≤ B/|y| := by
    simpa only [hzI] using hRank (z x y) (by rwa [hzI])
  have hMain (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc r H)
      (hs : x ∈ Icc c d ∨ h ≤ y) : ‖K (z x y)‖ ≤ Real.sqrt (C/y^3) := by
    have hy₀ := hr.trans_le hy.1
    simpa only [hzI,abs_of_pos hy₀] using hEnvelope (z x y) (by rwa [hzR])
      (by rwa [hzI,abs_of_pos hy₀]) (by rwa [hzR,hzI,abs_of_pos hy₀])
  have hFpc : ∀ p : ℝ × ℝ, p.1 ∉ Icc a b → F p = 0 := by
    intro p hp
    have h0 := image_eq_zero_of_notMem_tsupport (f := f) (fun hx => hp (hfSupp hx))
    have h1 := image_eq_zero_of_notMem_tsupport (f := deriv f) (fun hx => hp (hfSupp (tsupport_deriv_subset hx)))
    have h2 := image_eq_zero_of_notMem_tsupport (f := deriv (deriv f))
      (fun hx => hp (hfSupp (tsupport_deriv_subset (tsupport_deriv_subset hx))))
    simp [F,helfferDbarTwice,h0,h1,h2]
  have hFy : ∀ p : ℝ × ℝ, p.2 ∉ Icc (-H) H → F p = 0 := by
    intro p hp
    have h0 := image_eq_zero_of_notMem_tsupport (f := χ) (fun hx => hp (hχSupp hx))
    have h1 := image_eq_zero_of_notMem_tsupport (f := deriv χ) (fun hx => hp (hχSupp (tsupport_deriv_subset hx)))
    simp [F,helfferDbarTwice,h0,h1]
  have hRef (x y : ℝ) (hy : 0 < y) : F (x,-y) = conj (F (x,y)) := by
    have hz : (z x y).im ≠ 0 := by rw [hzI]; exact hy.ne'
    have hzC : z x (-y) = conj (z x y) := by
      simp only [z,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
      ring
    change helfferDbarTwice f χ x (-y)*K (z x (-y)) = _
    rw [hzC,helfferDbarTwice_conj_height heven,hReflect _ hz,map_mul]
  have hGlobal := norm_integral_le_smallStrip_add_two_upper_of_reflect hI hab hr hrH hFpc hFy hRef
  have hN (p : ℝ × ℝ) (_ : |p.2| ≤ r) : ‖(p.2 : ℂ)*K (z p.1 p.2)‖ ≤ B := by
    by_cases hy : p.2 = 0
    · simpa only [hy,Complex.ofReal_zero,zero_mul,norm_zero] using hB
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hKb p.1 hy) (abs_nonneg _)).trans_eq
        (by rw [← mul_div_assoc,mul_div_cancel_left₀ _ (abs_pos.mpr hy).ne'])
  have hf₂ := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2.continuous_deriv_one
  have hLi : Integrable (fun x => |deriv (deriv f) x|) :=
    hf₂.abs.integrable_of_hasCompactSupport hfS.deriv.deriv.abs
  have hL := norm_integral_helfferDbarTwice_mul_smallStrip_le (K := fun _ => B) (δ := fun _ => r)
    measurable_const (fun _ => hB) hf measurable_const (fun _ => hr.le) (fun _ => hre)
    hχ₁ (hLi.mul_const B) hN
  dsimp only at hL
  have hSmall : ‖∫ p in {p : ℝ × ℝ | |p.2| ≤ r}, F p‖ ≤ 2*B*r*L₂ := by
    refine hL.trans_eq ?_
    simp only [integral_const_mul,integral_mul_const,L₂]
    ring
  have hχflat (y : ℝ) (hy : y ∈ [[r,h]]) : |y| < e := by
    rw [uIcc_of_le hrh] at hy
    rw [abs_of_pos (hr.trans_le hy.1)]
    exact hy.2.trans_lt hhe
  have hUpper := norm_integral_interval_helfferDbarTwice_mul_positive_split_le hf hχ hac hcd hdb
    hr hrq hqh hhH hfa hfb hfc hfd
    (fun y hy => hχ₁ y (abs_lt.mp (hχflat y hy)))
    (fun y hy => deriv_helfferCutoff_eq_zero hχ₁ (hχflat y hy))
    (fun y _ => hχrange y) hK hC
    (fun x _ y hy => by
      rw [uIcc_of_le hrh] at hy
      simpa only [z,abs_of_pos (hr.trans_le hy.1)] using hKb x (hr.trans_le hy.1).ne')
    (fun x hx y hy => by
      rw [uIcc_of_le hcd] at hx
      rw [uIcc_of_le hrh] at hy
      exact hMain x y (Icc_subset_Icc hac hdb hx) ⟨hy.1,hy.2.trans hhH⟩ (Or.inl hx))
    (fun x hx y hy => by
      rw [uIcc_of_le hab] at hx
      rw [uIcc_of_le hhH] at hy
      exact hMain x y hx ⟨hrh.trans hy.1,hy.2⟩ (Or.inr hy.1))
  exact hGlobal.trans (add_le_add hSmall (mul_le_mul_of_nonneg_left hUpper (by norm_num : 0 ≤ (2:ℝ))))

end LevyProbe
