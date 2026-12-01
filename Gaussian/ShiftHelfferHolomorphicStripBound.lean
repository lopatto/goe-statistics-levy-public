module

public import Gaussian.ShiftHelfferHolomorphicStrip

/-! The two distinct envelopes in the nonreal Helffer–Sjöstrand strip. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

private theorem norm_intervalIntegral_mul_le_of_bound {a b : ℝ} (hab : a ≤ b)
    {u v : ℝ → ℂ} (hu : ContinuousOn u [[a,b]]) (hv : ContinuousOn v [[a,b]])
    {C : ℝ} (hC : ∀ x ∈ [[a,b]], u x ≠ 0 → ‖v x‖ ≤ C) :
    ‖∫ x in a..b, u x * v x‖ ≤ (∫ x in a..b, ‖u x‖) * C := by
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on hab (hu.mul hv).norm.intervalIntegrable
    (hu.norm.mul continuousOn_const).intervalIntegrable fun x hx => ?_
  have hx' : x ∈ [[a,b]] := by rwa [uIcc_of_le hab]
  by_cases h : u x = 0
  · simp only [h, zero_mul, norm_zero, le_refl]
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC x hx' h) (norm_nonneg _)

/-- On a nonreal strip, the horizontal derivative of the test and the
vertical derivative of the cutoff can use different error majorants.
The height integral retains both horizontal boundary contributions. -/
theorem norm_integral_interval_helfferDbarTwice_mul_of_holomorphic_both_edges_le_on
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b r H : ℝ} (hab : a ≤ b) (hrH : r ≤ H)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    {S : Set ℂ} (hS : IsOpen S)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]], (x : ℂ)+(y : ℂ)*Complex.I ∈ S)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F S)
    {A B : ℝ → ℝ}
    (hA : IntervalIntegrable (fun y => |χ y| * A y) volume r H)
    (hB : IntervalIntegrable (fun y => |deriv χ y| * B y) volume r H)
    (hA' : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]], deriv f x ≠ 0 →
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ A y)
    (hB' : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]], deriv χ y ≠ 0 →
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ B y) :
    let K (x y : ℝ) := F ((x : ℂ)+(y : ℂ)*Complex.I)
    let L₁ := ∫ x in a..b, |deriv f x|
    let L₀ := ∫ x in a..b, |f x|
    ‖∫ y in r..H, ∫ x in a..b, helfferDbarTwice f χ x y * K x y‖ ≤
      L₁ * ((∫ y in r..H, |χ y| * A y) + |r*χ r| * A r + |H*χ H| * A H) +
        L₀ * (∫ y in r..H, |deriv χ y| * B y) := by
  intro K L₁ L₀
  let T (y x : ℝ) := ((χ y : ℂ)*Complex.ofReal (deriv f x) +
    Complex.I*Complex.ofReal (deriv χ y)*(f x : ℂ))*K x y
  have hf' := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2.continuous
  have hχ' := hχ.continuous_deriv_one
  have hc : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ)+(p.1 : ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have hK : ContinuousOn (fun p : ℝ × ℝ => K p.2 p.1) ([[r,H]] ×ˢ [[a,b]]) := by
    apply hF.continuousOn.comp hc.continuousOn
    intro p hp
    exact hRect p.2 hp.2 p.1 hp.1
  have hT : ContinuousOn (uncurry T) ([[r,H]] ×ˢ [[a,b]]) := by
    have hχ₀ := Complex.continuous_ofReal.comp (hχ.continuous.comp (continuous_fst (Y := ℝ)))
    have hχ₁ := Complex.continuous_ofReal.comp (hχ'.comp (continuous_fst (Y := ℝ)))
    have hF₀ := Complex.continuous_ofReal.comp (hf.continuous.comp (continuous_snd (X := ℝ)))
    have hF₁ := Complex.continuous_ofReal.comp (hf'.comp (continuous_snd (X := ℝ)))
    exact ((hχ₀.mul hF₁).add ((continuous_const.mul hχ₁).mul hF₀)).continuousOn.mul hK
  have hT₁ := intervalIntegrable_integral_of_continuousOn_rectangle hab hT
  have hQ (y : ℝ) (hy : y ∈ [[r,H]]) :
      ‖∫ x in a..b, T y x‖ ≤ L₁ * (|χ y| * A y) + L₀ * (|deriv χ y| * B y) := by
    have hk : ContinuousOn (fun x => K x y) [[a,b]] :=
      hK.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hy,hx⟩)
    let U (x : ℝ) := Complex.ofReal (deriv f x)
    let V (x : ℝ) := Complex.ofReal (f x)
    have hU : Continuous U := Complex.continuous_ofReal.comp hf'
    have hV : Continuous V := Complex.continuous_ofReal.comp hf.continuous
    have hUlim := norm_intervalIntegral_mul_le_of_bound hab hU.continuousOn hk
      (C := A y) (fun x hx h => hA' x hx y hy (fun h0 => h (by simp [U,h0])))
    have hVlim : ‖(Complex.I*Complex.ofReal (deriv χ y)) * ∫ x in a..b, V x * K x y‖ ≤
        L₀ * (|deriv χ y| * B y) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases h : deriv χ y = 0
      · simp [h]
      · have hVlim := norm_intervalIntegral_mul_le_of_bound hab hV.continuousOn hk
          (C := B y) (fun x hx _ => hB' x hx y hy h)
        have hVint : (∫ x in a..b, ‖V x‖) = L₀ := by
          simp only [V,L₀,Complex.norm_real,Real.norm_eq_abs]
        rw [hVint] at hVlim
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hVlim (abs_nonneg _)
    have hUint : (∫ x in a..b, ‖U x‖) = L₁ := by
      simp only [U,L₁,Complex.norm_real,Real.norm_eq_abs]
    rw [hUint] at hUlim
    have hE : (∫ x in a..b, T y x) =
        (χ y : ℂ) * (∫ x in a..b, U x * K x y) +
          (Complex.I*Complex.ofReal (deriv χ y)) * (∫ x in a..b, V x * K x y) := by
      calc
        _ = ∫ x in a..b, (χ y : ℂ)*(U x*K x y) +
            (Complex.I*Complex.ofReal (deriv χ y))*(V x*K x y) := by
          apply intervalIntegral.integral_congr
          intro x _
          unfold T U V
          ring
        _ = _ := by
          have hu : IntervalIntegrable (fun x => U x * K x y) volume a b :=
            (hU.continuousOn.mul hk).intervalIntegrable
          have hv : IntervalIntegrable (fun x => V x * K x y) volume a b :=
            (hV.continuousOn.mul hk).intervalIntegrable
          rw [intervalIntegral.integral_add (hu.const_mul _) (hv.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hE]
    refine (norm_add_le _ _).trans (add_le_add ?_ hVlim)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hUlim (abs_nonneg _)
  have hTI : ‖∫ y in r..H, ∫ x in a..b, T y x‖ ≤
      L₁ * (∫ y in r..H, |χ y| * A y) + L₀ * (∫ y in r..H, |deriv χ y| * B y) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hrH).trans ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hA.const_mul _) (hB.const_mul _)]
    exact intervalIntegral.integral_mono_on hrH hT₁.norm
      ((hA.const_mul _).add (hB.const_mul _)) fun y hy => hQ y (by rwa [uIcc_of_le hrH])
  have hkr : ContinuousOn (fun x => K x r) [[a,b]] :=
    hK.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨left_mem_uIcc,hx⟩)
  have hBd := norm_intervalIntegral_mul_le_of_bound hab
    (Complex.continuous_ofReal.comp hf').continuousOn hkr (C := A r)
    (fun x hx hd => hA' x hx r left_mem_uIcc (fun h0 => hd (by simp [h0])))
  have hBdv : ‖((r*χ r : ℝ) : ℂ) * ∫ x in a..b, Complex.ofReal (deriv f x)*K x r‖ ≤
      L₁ * (|r*χ r| * A r) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_left hBd (abs_nonneg (r * χ r))
    simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,mul_left_comm,L₁] using h
  have hkH : ContinuousOn (fun x => K x H) [[a,b]] :=
    hK.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨right_mem_uIcc,hx⟩)
  have hBdH := norm_intervalIntegral_mul_le_of_bound hab
    (Complex.continuous_ofReal.comp hf').continuousOn hkH (C := A H)
    (fun x hx hd => hA' x hx H right_mem_uIcc (fun h0 => hd (by simp [h0])))
  have hBdvH : ‖((H*χ H : ℝ) : ℂ) * ∫ x in a..b, Complex.ofReal (deriv f x)*K x H‖ ≤
      L₁ * (|H*χ H| * A H) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_left hBdH (abs_nonneg (H*χ H))
    simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,mul_left_comm,L₁] using h
  rw [integral_interval_helfferDbarTwice_mul_of_holomorphic_both_edges_on hf hχ hab ha hb hS hRect hF]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add hTI hBdv) hBdvH).trans_eq (by ring)

/-- The strip norm bound when the kernel is holomorphic on both
nonreal half-planes. -/
theorem norm_integral_interval_helfferDbarTwice_mul_of_holomorphic_both_edges_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b r H : ℝ} (hab : a ≤ b) (hrH : r ≤ H)
    (hNonreal : ∀ y ∈ [[r,H]], y ≠ 0)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0})
    {A B : ℝ → ℝ}
    (hA : IntervalIntegrable (fun y => |χ y| * A y) volume r H)
    (hB : IntervalIntegrable (fun y => |deriv χ y| * B y) volume r H)
    (hA' : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]], deriv f x ≠ 0 →
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ A y)
    (hB' : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]], deriv χ y ≠ 0 →
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ B y) :
    let K (x y : ℝ) := F ((x : ℂ)+(y : ℂ)*Complex.I)
    let L₁ := ∫ x in a..b, |deriv f x|
    let L₀ := ∫ x in a..b, |f x|
    ‖∫ y in r..H, ∫ x in a..b, helfferDbarTwice f χ x y * K x y‖ ≤
      L₁ * ((∫ y in r..H, |χ y| * A y) + |r*χ r| * A r + |H*χ H| * A H) +
        L₀ * (∫ y in r..H, |deriv χ y| * B y) := by
  apply norm_integral_interval_helfferDbarTwice_mul_of_holomorphic_both_edges_le_on
    hf hχ hab hrH ha hb ((isClosed_eq Complex.continuous_im continuous_const).isOpen_compl)
    _ hF hA hB hA' hB'
  intro x _ y hy
  simpa [Complex.mul_im] using hNonreal y hy

/-- On a nonreal strip, the horizontal derivative of the test and the
vertical derivative of the cutoff can use different error majorants.
The height integral retains the exact lower boundary contribution. -/
theorem norm_integral_interval_helfferDbarTwice_mul_of_holomorphic_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b r H : ℝ} (hab : a ≤ b) (hrH : r ≤ H)
    (hNonreal : ∀ y ∈ [[r,H]], y ≠ 0)
    (ha : deriv f a = 0) (hb : deriv f b = 0) (hH : χ H = 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0})
    {A B : ℝ → ℝ}
    (hA : IntervalIntegrable (fun y => |χ y| * A y) volume r H)
    (hB : IntervalIntegrable (fun y => |deriv χ y| * B y) volume r H)
    (hA' : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]], deriv f x ≠ 0 →
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ A y)
    (hB' : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]], deriv χ y ≠ 0 →
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ B y) :
    let K (x y : ℝ) := F ((x : ℂ)+(y : ℂ)*Complex.I)
    let L₁ := ∫ x in a..b, |deriv f x|
    let L₀ := ∫ x in a..b, |f x|
    ‖∫ y in r..H, ∫ x in a..b, helfferDbarTwice f χ x y * K x y‖ ≤
      L₁ * ((∫ y in r..H, |χ y| * A y) + |r*χ r| * A r) +
        L₀ * (∫ y in r..H, |deriv χ y| * B y) := by
  simpa only [hH,mul_zero,abs_zero,zero_mul,add_zero] using
    norm_integral_interval_helfferDbarTwice_mul_of_holomorphic_both_edges_le
      hf hχ hab hrH hNonreal ha hb hF hA hB hA' hB'

end LevyProbe
