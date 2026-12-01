module

public import Gaussian.ShiftHelfferWardStripBounds
public import Gaussian.ShiftHelfferStripSubrectangles

/-! The upper deletion contour splits at the height balance and the
native-to-global chart transition, with the far-energy rank error explicit. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

/-- The upper half of the source deletion estimate uses the native Ward
law only in the central energy window below the global high strip. -/
theorem norm_integral_interval_helfferDbarTwice_mul_positive_split_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b c d r q h H : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hr : 0 < r) (hrq : r ≤ q) (hqh : q ≤ h) (hhH : h ≤ H)
    (hfa : deriv f a = 0) (hfb : deriv f b = 0)
    (hfc : deriv f c = 0) (hfd : deriv f d = 0)
    (hχflat : ∀ y ∈ [[r,h]], χ y = 1) (hχ'flat : ∀ y ∈ [[r,h]], deriv χ y = 0)
    (hχrange : ∀ y ∈ [[r,H]], |χ y| ≤ 1)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0})
    {C B : ℝ} (hC : 0 ≤ C)
    (hRank : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,h]],
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ B/y)
    (hNative : ∀ x ∈ [[c,d]], ∀ y ∈ [[r,h]],
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ Real.sqrt (C/y^3))
    (hHigh : ∀ x ∈ [[a,b]], ∀ y ∈ [[h,H]],
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ Real.sqrt (C/y^3)) :
    let U (y x : ℝ) := helfferDbarTwice f χ x y*F ((x : ℂ)+(y : ℂ)*Complex.I)
    ‖∫ y in r..H, ∫ x in a..b, U y x‖ ≤
      (∫ x in c..d, |deriv (deriv f) x|)*(2*Real.sqrt C*Real.sqrt q) +
        (∫ x in c..d, |deriv f x|)*(4*Real.sqrt C/Real.sqrt q) +
        ((∫ x in a..c, |deriv (deriv f) x|)+(∫ x in d..b, |deriv (deriv f) x|))*(B*(h-r)) +
        (∫ x in a..b, |deriv f x|)*(4*Real.sqrt C/Real.sqrt h) +
        (∫ x in a..b, |f x|)*(∫ y in h..H, |deriv χ y| *Real.sqrt (C/y^3)) := by
  intro U
  have hab := hac.trans (hcd.trans hdb)
  have hrh := hrq.trans hqh
  have hrH := hrh.trans hhH
  have hh := hr.trans_le hrh
  have hq := hr.trans_le hrq
  have hSub (a b c d : ℝ) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : [[c,d]] ⊆ [[a,b]] := by
    rw [uIcc_of_le hcd,uIcc_of_le (hac.trans (hcd.trans hdb))]
    exact Icc_subset_Icc hac hdb
  have hYr := hSub r H r h le_rfl hrh hhH
  have hYH := hSub r H h H hrh hhH le_rfl
  have hYrq := hSub r h r q le_rfl hrq hqh
  have hYqh := hSub r h q h hrq hqh le_rfl
  have hXl := hSub a b a c le_rfl hac (hcd.trans hdb)
  have hXc := hSub a b c d hac hcd hdb
  have hXr := hSub a b d b (hac.trans hcd) hdb le_rfl
  have hf₁ : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2
  have hf₀ := hf.continuous
  have hf' := hf₁.continuous
  have hf'' := hf₁.continuous_deriv_one
  have hχ₀ := hχ.continuous
  have hχ' := hχ.continuous_deriv_one
  have hD : Continuous (fun p : ℝ × ℝ => helfferDbarTwice f χ p.2 p.1) := by
    unfold helfferDbarTwice
    fun_prop
  have hZ : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ)+(p.1 : ℂ)*Complex.I) := by fun_prop
  have hK : ContinuousOn (fun p : ℝ × ℝ => F ((p.2 : ℂ)+(p.1 : ℂ)*Complex.I))
      ([[r,H]] ×ˢ [[a,b]]) := by
    apply hF.continuousOn.comp hZ.continuousOn
    intro p hp
    have hy := hp.1
    rw [uIcc_of_le hrH] at hy
    simpa [Complex.mul_im] using (hr.trans_le hy.1).ne'
  have hU : ContinuousOn (uncurry U) ([[r,H]] ×ˢ [[a,b]]) := hD.continuousOn.mul hK
  have hUrh : ContinuousOn (uncurry U) ([[r,h]] ×ˢ [[a,b]]) :=
    hU.mono (fun p hp => ⟨hYr hp.1,hp.2⟩)
  have hUhH : ContinuousOn (uncurry U) ([[h,H]] ×ˢ [[a,b]]) :=
    hU.mono (fun p hp => ⟨hYH hp.1,hp.2⟩)
  have hUrq : ContinuousOn (uncurry U) ([[r,q]] ×ˢ [[c,d]]) :=
    hUrh.mono (fun p hp => ⟨hYrq hp.1,hXc hp.2⟩)
  have hUqh : ContinuousOn (uncurry U) ([[q,h]] ×ˢ [[c,d]]) :=
    hUrh.mono (fun p hp => ⟨hYqh hp.1,hXc hp.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_integral_of_continuousOn_rectangle hab hUrh)
    (intervalIntegrable_integral_of_continuousOn_rectangle hab hUhH)]
  rw [integral_interval_rect_split_horizontal hac hcd hdb hrh hUrh]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_integral_of_continuousOn_rectangle hcd hUrq)
    (intervalIntegrable_integral_of_continuousOn_rectangle hcd hUqh)]
  have hL := norm_integral_interval_helfferDbarTwice_mul_flat_rank_le hf hac hr hrh
    hχflat hχ'flat hF (fun x hx y hy => hRank x (hXl hx) y hy)
  have hR := norm_integral_interval_helfferDbarTwice_mul_flat_rank_le hf hdb hr hrh
    hχflat hχ'flat hF (fun x hx y hy => hRank x (hXr hx) y hy)
  have hM := norm_integral_interval_helfferDbarTwice_mul_flat_ward_le hf hcd hr hrq
    (fun y hy => hχflat y (hYrq hy)) (fun y hy => hχ'flat y (hYrq hy)) hF hC
    (fun x hx y hy => hNative x hx y (hYrq hy))
  have hQ := norm_integral_interval_helfferDbarTwice_mul_holomorphic_ward_le hf hχ hcd hq hqh
    hfc hfd (fun y hy => hχrange y (hYr (hYqh hy))) hF hC
    (fun x hx y hy => hNative x hx y (hYqh hy))
  have hH := norm_integral_interval_helfferDbarTwice_mul_holomorphic_ward_le hf hχ hab hh hhH
    hfa hfb (fun y hy => hχrange y (hYH hy)) hF hC hHigh
  dsimp only at hL hR hM hQ hH
  have hNoCut : (∫ y in q..h, |deriv χ y| *Real.sqrt (C/y^3)) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro y hy
    simp only [hχ'flat y (hYqh hy),abs_zero,zero_mul]
  simp only [hNoCut,mul_zero,add_zero] at hQ
  let L := ∫ y in r..h, ∫ x in a..c, U y x
  let M₁ := ∫ y in r..q, ∫ x in c..d, U y x
  let M₂ := ∫ y in q..h, ∫ x in c..d, U y x
  let R := ∫ y in r..h, ∫ x in d..b, U y x
  let P := ∫ y in h..H, ∫ x in a..b, U y x
  change ‖L+(M₁+M₂)+R+P‖ ≤ _
  have hMC := (norm_add_le M₁ M₂).trans (add_le_add hM hQ)
  have hLC := (norm_add_le L (M₁+M₂)).trans (add_le_add hL hMC)
  have hRC := (norm_add_le (L+(M₁+M₂)) R).trans (add_le_add hLC hR)
  exact ((norm_add_le (L+(M₁+M₂)+R) P).trans (add_le_add hRC hH)).trans_eq (by ring)

end LevyProbe
