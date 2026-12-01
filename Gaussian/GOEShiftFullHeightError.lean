module

public import Gaussian.GOEShiftCharacteristicIdentity
public import Gaussian.GOEShiftSmallHeightError
public import Gaussian.GOEShiftHighHeightError
public import Gaussian.GOEShiftResidualReflection
public import Gaussian.ShiftHelfferRectangleSplit

/-! The complete quantitative error in the finite GOE characteristic ODE. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace LevyProbe

/-- The small strip and two outer strips together, before multiplication by
the Helffer–Sjöstrand factor in the characteristic equation. -/
def goeShiftFullHeightErrorEnvelope (n : ℕ) (δ p : ℝ) (f : ℝ → ℝ) (C₁ s r H d Lχ : ℝ) :
    ℝ :=
  let L₀ := ∫ x, |f x|
  let L₁ := ∫ x, |deriv f x|
  let L₂ := ∫ x, |deriv (deriv f) x|
  let U := goeShiftLoopQuadraticErrorCoefficient n δ p f s
  let V := goeShiftLoopLinearErrorCoefficient δ p f C₁ s
  let A := 2 * (n : ℝ) * (δ * Real.pi + 2*p) +
    (2 * |s|) * d⁻¹ * (Real.pi⁻¹ * Real.sqrt (C₁ * L₁) * Real.sqrt (Real.pi*r))
  let B := L₁ * (2*(d⁻¹*U)*r⁻¹ + (d⁻¹*V)*(1+Real.log (H/r))) +
    L₀ * Lχ * (Real.sqrt H)⁻¹ * (U*(H/2)⁻¹^2 + V*(H/2)⁻¹)
  2*r*L₂*A + 2*B

private theorem deriv_eq_zero_of_eq_zero_off_closed {u : ℝ → ℝ}
    {J : Set ℝ} (hJ : IsClosed J) (hZero : ∀ x ∉ J, u x = 0) :
    ∀ x ∉ J, deriv u x = 0 := by
  intro x hx
  have hm : ∀ᶠ y in 𝓝 x, y ∉ J := hJ.isOpen_compl.mem_nhds hx
  have he : u =ᶠ[𝓝 x] fun _ => 0 := hm.mono hZero
  rw [he.deriv_eq, deriv_const]

/-- The error of the actual centered GOE characteristic ODE is bounded
by the three strip estimates from the empirical CDF event. -/
theorem norm_deriv_charFun_goe_centeredShift_add_variance_le_fullHeight
    {n : ℕ} (hn : 0 < n) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ w ∈ G, ∀ u : ℝ,
      |(empiricalSpectralMeasure w).real (Iic u) - goeSemicircleMeasure.real (Iic u)| ≤ δ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {C₁ : ℝ} (hC₁ : ∀ x, |deriv f x| ≤ C₁)
    {a b r H d e : ℝ} (hab : a ≤ b) (hr : 0 < r) (hrH : r ≤ H) (hd : 0 < d) (hre : r < e)
    (hfoff : ∀ x ∉ Icc a b, f x = 0) (hχoff : ∀ y ∉ Icc (-H) H, χ y = 0)
    (ha : deriv f a = 0) (hb : deriv f b = 0) (hχH : χ H = 0)
    (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1) (heven : ∀ y, χ (-y) = χ y)
    (hχ₁ : ∀ y ∈ Icc r H, |χ y| ≤ 1)
    (hχband : ∀ y ∈ Icc r H, deriv χ y ≠ 0 → H/2 ≤ y)
    (hEdge₁ : ∀ x, deriv f x ≠ 0 → d ≤ |x-2| ∧ d ≤ |x+2|)
    (hEdge₂ : ∀ x, deriv (deriv f) x ≠ 0 → d ≤ |x-2| ∧ d ≤ |x+2|)
    (s : ℝ) :
    let φ := charFun ((goe n).map (centeredShiftSpectralStatistic (goe n) f))
    ‖deriv φ s + (goeShiftCharacteristicVariance f * s) • φ s‖ ≤
      (2*Real.pi)⁻¹ * goeShiftFullHeightErrorEnvelope n δ ((goe n).real Gᶜ) f C₁ s r H d
        (∫ y in r..H, |deriv χ y|) := by
  intro φ
  let F (s : ℝ) (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 *
    goeShiftCharacteristicComplexResidual n f s ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I)
  let S : Set (ℝ × ℝ) := {p | |p.2| ≤ r}
  let T := ∫ y in r..H, |deriv χ y|
  let p := (goe n).real Gᶜ
  let L₀ := ∫ x, |f x|
  let L₁ := ∫ x, |deriv f x|
  let L₂ := ∫ x, |deriv (deriv f) x|
  let A (t : ℝ) := 2 * (n : ℝ) * (δ * Real.pi + 2*p) +
    (2 * |t|) * d⁻¹ * (Real.pi⁻¹ * Real.sqrt (C₁ * L₁) * Real.sqrt (Real.pi*r))
  let B (t : ℝ) :=
    let U := goeShiftLoopQuadraticErrorCoefficient n δ p f t
    let V := goeShiftLoopLinearErrorCoefficient δ p f C₁ t
    L₁ * (2*(d⁻¹*U)*r⁻¹ + (d⁻¹*V)*(1+Real.log (H/r))) +
      L₀ * T * (Real.sqrt H)⁻¹ * (U*(H/2)⁻¹^2 + V*(H/2)⁻¹)
  have h₁ := deriv_eq_zero_of_eq_zero_off_closed isClosed_Icc hfoff
  have h₂ := deriv_eq_zero_of_eq_zero_off_closed isClosed_Icc h₁
  have hχ' := deriv_eq_zero_of_eq_zero_off_closed isClosed_Icc hχoff
  have hI := deriv_charFun_goe_centeredShift_add_variance_eq_helffer_residual
    n hf hχ hfs hχs (hr.trans hre) hflat heven s
  have hsuppX (q : ℝ × ℝ) (hq : q.1 ∉ Icc a b) : F s q = 0 := by
    simp only [F, helfferDbarTwice, hfoff q.1 hq, h₁ q.1 hq, h₂ q.1 hq,
      Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  have hsuppY (q : ℝ × ℝ) (hq : q.2 ∉ Icc (-H) H) : F s q = 0 := by
    simp only [F, helfferDbarTwice, hχoff q.2 hq, hχ' q.2 hq,
      Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  have hSplit := integral_eq_smallStrip_add_upper_lower hI.1 hab hr.le hrH hsuppX hsuppY
  have hLow : ‖∫ q in S, F s q‖ ≤ 2*r*L₂*A s :=
    norm_integral_goeShiftCharacteristicComplexResidual_smallStrip_le
      hn hG hδ₀ hδ hf hfs hC₁ hr.le hre hd hflat hEdge₂ s
  have hL₁ : (∫ x in a..b, |deriv f x|) = L₁ := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [h₁ x hx, abs_zero]
  have hL₀ : (∫ x in a..b, |f x|) = L₀ := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hfoff x hx, abs_zero]
  have hHigh (t : ℝ) : ‖∫ y in r..H, ∫ x in a..b, F t (x,y)‖ ≤ B t := by
    have h := norm_integral_goeShiftCharacteristicComplexResidual_highStrip_le
      hn hG hδ₀ hδ hf hfs hχ hC₁ hab hr hrH hd ha hb hχH hχ₁ hχband
      (fun x _ hx => hEdge₁ x hx) t
    dsimp only at h
    rw [hL₁, hL₀] at h
    exact h
  have hLower : ‖∫ y in (-H)..(-r), ∫ x in a..b, F s (x,y)‖ ≤ B s := by
    change ‖∫ y in (-H)..(-r), ∫ x in a..b, helfferDbarTwice f χ x y *
      goeShiftCharacteristicComplexResidual n f s ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ _
    rw [integral_goeShiftCharacteristicResidual_lower_eq_conj_upper
      hf.continuous.measurable hχ heven hab hr hrH s, Complex.norm_conj]
    simpa only [B, goeShiftLoopQuadraticErrorCoefficient,
      goeShiftLoopLinearErrorCoefficient, abs_neg] using hHigh (-s)
  have hNorm : ‖∫ q, F s q‖ ≤ 2*r*L₂*A s + 2*B s := by
    rw [hSplit]
    exact (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add hLow (hHigh s))) hLower).trans_eq (by ring))
  rw [hI.2, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*Real.pi), one_div]
  exact mul_le_mul_of_nonneg_left hNorm (by positivity)

end LevyProbe
