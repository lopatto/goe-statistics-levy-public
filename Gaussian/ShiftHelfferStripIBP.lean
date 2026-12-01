module

public import Gaussian.ShiftHelfferScalar
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-! Integration by parts on the nonreal rectangle in LSY v4 (6.252). -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

private theorem integrableOn_rectangle_of_continuousOn {F : ℝ → ℝ → ℂ}
    {a b r H : ℝ} (hF : ContinuousOn (uncurry F) ([[r,H]] ×ˢ [[a,b]])) :
    IntegrableOn (uncurry F) (uIoc r H ×ˢ uIoc a b) :=
  (hF.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- A continuous complex integrand on a closed rectangle gives an
interval-integrable inner integral. -/
theorem intervalIntegrable_integral_of_continuousOn_rectangle {F : ℝ → ℝ → ℂ}
    {a b r H : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (uncurry F) ([[r,H]] ×ˢ [[a,b]])) :
    IntervalIntegrable (fun y => ∫ x in a..b, F y x) volume r H := by
  have hI := integrableOn_rectangle_of_continuousOn hF
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hI
  rw [intervalIntegrable_iff]
  change Integrable _ (volume.restrict (uIoc r H))
  simpa only [intervalIntegral.integral_of_le hab, uIoc_of_le hab, uncurry] using hI.integral_prod_left

/-- Analyticity moves the second horizontal derivative off the test in the
nonreal strip, with both horizontal edges retained at their exact orientation. -/
theorem integral_interval_helfferDbarTwice_mul_of_cauchyRiemann_both_edges
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b r H : ℝ} (hab : a ≤ b)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    {K L : ℝ → ℝ → ℂ}
    (hK : ContinuousOn (uncurry K) ([[a,b]] ×ˢ [[r,H]]))
    (hL : ContinuousOn (uncurry L) ([[a,b]] ×ˢ [[r,H]]))
    (hX : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]], HasDerivAt (fun u => K u y) (L x y) x)
    (hY : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]],
      HasDerivAt (K x) (Complex.I * L x y) y) :
    (∫ y in r..H, ∫ x in a..b, helfferDbarTwice f χ x y * K x y) =
      (∫ y in r..H, ∫ x in a..b,
        ((χ y : ℂ) * (Complex.ofReal (deriv f x)) + Complex.I * (Complex.ofReal (deriv χ y)) * (f x : ℂ)) * K x y) +
      ((r * χ r : ℝ) : ℂ) * (∫ x in a..b, (Complex.ofReal (deriv f x)) * K x r) -
      ((H * χ H : ℝ) : ℂ) * ∫ x in a..b, (Complex.ofReal (deriv f x)) * K x H := by
  let G (y x : ℝ) := ((χ y : ℂ) * (Complex.ofReal (deriv f x)) +
    Complex.I * (Complex.ofReal (deriv χ y)) * (f x : ℂ)) * K x y
  let B (y x : ℝ) := ((χ y : ℂ) + (y : ℂ) * (Complex.ofReal (deriv χ y))) * (Complex.ofReal (deriv f x)) * K x y +
    (y : ℂ) * (χ y : ℂ) * (Complex.ofReal (deriv f x)) * (Complex.I * L x y)
  have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1+1) f from hf)).2.2
  have hf₀ := hf.continuous
  have hf₁ := hf'.continuous
  have hf₂ := hf'.continuous_deriv_one
  have hχ₀ := hχ.continuous
  have hχ₁ := hχ.continuous_deriv_one
  have hKr : ContinuousOn (fun p : ℝ × ℝ => K p.2 p.1) ([[r,H]] ×ˢ [[a,b]]) :=
    hK.comp continuous_swap.continuousOn (fun _ hp => ⟨hp.2, hp.1⟩)
  have hLr : ContinuousOn (fun p : ℝ × ℝ => L p.2 p.1) ([[r,H]] ×ˢ [[a,b]]) :=
    hL.comp continuous_swap.continuousOn (fun _ hp => ⟨hp.2, hp.1⟩)
  have hχr : Continuous (fun p : ℝ × ℝ => (χ p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (hχ₀.comp continuous_fst)
  have hχ'r : Continuous (fun p : ℝ × ℝ => Complex.ofReal (deriv χ p.1)) :=
    Complex.continuous_ofReal.comp (hχ₁.comp continuous_fst)
  have hFr : Continuous (fun p : ℝ × ℝ => (f p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (hf₀.comp continuous_snd)
  have hF'r : Continuous (fun p : ℝ × ℝ => Complex.ofReal (deriv f p.2)) :=
    Complex.continuous_ofReal.comp (hf₁.comp continuous_snd)
  have hYr : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hGc : ContinuousOn (uncurry G) ([[r,H]] ×ˢ [[a,b]]) :=
    ((hχr.mul hF'r).add ((continuous_const.mul hχ'r).mul hFr)).continuousOn.mul hKr
  have hBc : ContinuousOn (uncurry B) ([[r,H]] ×ˢ [[a,b]]) :=
    (((hχr.add (hYr.mul hχ'r)).mul hF'r).continuousOn.mul hKr).add
      (((hYr.mul hχr).mul hF'r).continuousOn.mul (continuousOn_const.mul hLr))
  have hHorz (y : ℝ) (hy : y ∈ [[r,H]]) :
      (∫ x in a..b, helfferDbarTwice f χ x y * K x y) =
        (∫ x in a..b, G y x) - ∫ x in a..b, B y x := by
    have hk : ContinuousOn (fun x => K x y) [[a,b]] :=
      hK.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hy⟩)
    have hl : ContinuousOn (fun x => L x y) [[a,b]] :=
      hL.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hy⟩)
    have hGcy : ContinuousOn (G y) [[a,b]] :=
      hGc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hy,hx⟩)
    have hBcy : ContinuousOn (B y) [[a,b]] :=
      hBc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hy,hx⟩)
    have hF (x : ℝ) : HasDerivAt (fun t => (Complex.ofReal (deriv f t)))
        (Complex.ofReal (deriv (deriv f) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        ((hf'.differentiable (by norm_num) x).hasDerivAt)
    have hIP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := b) (u := fun x => (Complex.ofReal (deriv f x)))
      (v := fun x => K x y) (fun x _ => hF x) (fun x hx => hX x hx y hy)
      ((Complex.continuous_ofReal.comp hf₂).intervalIntegrable a b) hl.intervalIntegrable
    simp only [ha, hb, Complex.ofReal_zero, zero_mul, sub_self, zero_sub] at hIP
    let U (x : ℝ) := Complex.I * (y : ℂ) * (χ y : ℂ) *
      ((Complex.ofReal (deriv (deriv f) x)) * K x y)
    let V (x : ℝ) := Complex.I * (y : ℂ) * (χ y : ℂ) * ((Complex.ofReal (deriv f x)) * L x y)
    let T (x : ℝ) := (Complex.I * (Complex.ofReal (deriv χ y)) * (f x : ℂ) -
      (y : ℂ) * (Complex.ofReal (deriv χ y)) * (Complex.ofReal (deriv f x))) * K x y
    have hUV : (∫ x in a..b, U x) = -(∫ x in a..b, V x) := by
      simp only [U,V,intervalIntegral.integral_const_mul]
      rw [hIP, mul_neg, neg_neg]
    have hUi : IntervalIntegrable U volume a b := by
      apply ContinuousOn.intervalIntegrable
      unfold U
      fun_prop
    have hVi : IntervalIntegrable V volume a b := by
      apply ContinuousOn.intervalIntegrable
      unfold V
      fun_prop
    have hTi : IntervalIntegrable T volume a b := by
      apply ContinuousOn.intervalIntegrable
      unfold T
      fun_prop
    calc
      _ = ∫ x in a..b, T x + U x := by
        apply intervalIntegral.integral_congr
        intro x _
        unfold T U helfferDbarTwice
        ring_nf
        rw [Complex.I_sq]
        ring
      _ = (∫ x in a..b, T x) - ∫ x in a..b, V x := by
        rw [intervalIntegral.integral_add hTi hUi, hUV, sub_eq_add_neg]
      _ = ∫ x in a..b, T x - V x := (intervalIntegral.integral_sub hTi hVi).symm
      _ = ∫ x in a..b, G y x - B y x := by
        apply intervalIntegral.integral_congr
        intro x _
        unfold T V G B
        ring
      _ = _ := intervalIntegral.integral_sub hGcy.intervalIntegrable hBcy.intervalIntegrable
  have hVert (x : ℝ) (hx : x ∈ [[a,b]]) :
      (∫ y in r..H, B y x) = ((H * χ H : ℝ) : ℂ) * ((Complex.ofReal (deriv f x)) * K x H) -
        ((r * χ r : ℝ) : ℂ) * ((Complex.ofReal (deriv f x)) * K x r) := by
    have hbC : ContinuousOn (fun y => B y x) [[r,H]] :=
      hBc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hy => ⟨hy,hx⟩)
    have hD (y : ℝ) (hy : y ∈ [[r,H]]) :
        HasDerivAt (fun t : ℝ => (t : ℂ) * (χ t : ℂ) * (Complex.ofReal (deriv f x)) * K x t)
          (B y x) y := by
      have hCast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)
      have hχCast : HasDerivAt (fun t => (χ t : ℂ)) (Complex.ofReal (deriv χ y)) y :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
          ((hχ.differentiable (by norm_num) y).hasDerivAt)
      convert ((hCast.fun_mul hχCast).mul_const (Complex.ofReal (deriv f x))).fun_mul (hY x hx y hy) using 1
      unfold B
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hbC.intervalIntegrable,
      Complex.ofReal_mul,Complex.ofReal_mul]
    ring
  have hF (y : ℝ) (hy : y ∈ [[r,H]]) :
      IntervalIntegrable (fun x => (Complex.ofReal (deriv f x)) * K x y) volume a b := by
    have hk := hK.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => show (x,y) ∈ ([[a,b]] ×ˢ [[r,H]]) from ⟨hx,hy⟩)
    exact ((Complex.continuous_ofReal.comp hf₁).continuousOn.mul hk).intervalIntegrable
  have hEdge : (∫ x in a..b, ∫ y in r..H, B y x) =
      ((H * χ H : ℝ) : ℂ) * (∫ x in a..b, (Complex.ofReal (deriv f x)) * K x H) -
      ((r * χ r : ℝ) : ℂ) * (∫ x in a..b, (Complex.ofReal (deriv f x)) * K x r) := by
    rw [intervalIntegral.integral_congr hVert,
      intervalIntegral.integral_sub ((hF H right_mem_uIcc).const_mul _) ((hF r left_mem_uIcc).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  calc
    _ = ∫ y in r..H, (∫ x in a..b, G y x) - ∫ x in a..b, B y x :=
      intervalIntegral.integral_congr hHorz
    _ = (∫ y in r..H, ∫ x in a..b, G y x) - ∫ y in r..H, ∫ x in a..b, B y x :=
      intervalIntegral.integral_sub (intervalIntegrable_integral_of_continuousOn_rectangle hab hGc)
        (intervalIntegrable_integral_of_continuousOn_rectangle hab hBc)
    _ = _ := by
      rw [intervalIntegral_intervalIntegral_swap (integrableOn_rectangle_of_continuousOn hBc),hEdge]
      dsimp only [G]
      ring

/-- Analyticity moves the second horizontal derivative off the test in the
nonreal strip. The lower edge term keeps the exact cutoff and orientation. -/
theorem integral_interval_helfferDbarTwice_mul_of_cauchyRiemann
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b r H : ℝ} (hab : a ≤ b)
    (ha : deriv f a = 0) (hb : deriv f b = 0) (hH : χ H = 0)
    {K L : ℝ → ℝ → ℂ}
    (hK : ContinuousOn (uncurry K) ([[a,b]] ×ˢ [[r,H]]))
    (hL : ContinuousOn (uncurry L) ([[a,b]] ×ˢ [[r,H]]))
    (hX : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]], HasDerivAt (fun u => K u y) (L x y) x)
    (hY : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]],
      HasDerivAt (K x) (Complex.I * L x y) y) :
    (∫ y in r..H, ∫ x in a..b, helfferDbarTwice f χ x y * K x y) =
      (∫ y in r..H, ∫ x in a..b,
        ((χ y : ℂ) * (Complex.ofReal (deriv f x)) + Complex.I * (Complex.ofReal (deriv χ y)) * (f x : ℂ)) * K x y) +
      ((r * χ r : ℝ) : ℂ) * ∫ x in a..b, (Complex.ofReal (deriv f x)) * K x r := by
  simpa only [hH,mul_zero,Complex.ofReal_zero,zero_mul,sub_zero] using
    integral_interval_helfferDbarTwice_mul_of_cauchyRiemann_both_edges hf hχ hab ha hb hK hL hX hY

end LevyProbe
