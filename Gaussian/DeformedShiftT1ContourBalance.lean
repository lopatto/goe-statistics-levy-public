module

public import Gaussian.DeformedShiftT1HeightBalance
public import Gaussian.ShiftHelfferHolomorphicStripBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Lower strip and contour-edge estimates for the first shift trace error. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

/-- On a flat positive strip, keep the height in the almost-analytic
derivative below the splitting height. Above it, use the holomorphic
contour identity and keep both horizontal boundaries. -/
theorem norm_integral_interval_helfferDbarTwice_mul_split_le_on
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b ell q h : ℝ} (hab : a ≤ b) (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQh : q ≤ h)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hFlat : ∀ y ∈ [[ell,h]], χ y = 1) (hFlat' : ∀ y ∈ [[ell,h]], deriv χ y = 0)
    {S : Set ℂ} (hS : IsOpen S)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], (x : ℂ)+(y : ℂ)*Complex.I ∈ S)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F S)
    {A : ℝ → ℝ} (hA : ContinuousOn A [[ell,h]])
    (hBound : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ A y) :
    let K (x y : ℝ) := F ((x : ℂ)+(y : ℂ)*Complex.I)
    let L₁ := ∫ x in a..b, |deriv f x|
    let L₂ := ∫ x in a..b, |deriv (deriv f) x|
    ‖∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*K x y‖ ≤
      L₂*(∫ y in ell..q, y*A y)+L₁*((∫ y in q..h, A y)+q*A q+h*A h) := by
  intro K L₁ L₂
  have hq := hEll.trans_le hEllQ
  have hh := hq.trans_le hQh
  have hEllh := hEllQ.trans hQh
  have hLow : [[ell,q]] ⊆ [[ell,h]] := by
    rw [uIcc_of_le hEllQ,uIcc_of_le hEllh]
    exact Icc_subset_Icc_right hQh
  have hUp : [[q,h]] ⊆ [[ell,h]] := by
    rw [uIcc_of_le hQh,uIcc_of_le hEllh]
    exact Icc_subset_Icc_left hEllQ
  let f₂ := deriv (deriv f)
  let T (y x : ℝ) := Complex.I*(y : ℂ)*Complex.ofReal (f₂ x)*K x y
  let V (y : ℝ) := ∫ x in a..b, helfferDbarTwice f χ x y*K x y
  let V₀ (y : ℝ) := ∫ x in a..b, T y x
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2
  have hf₂ : Continuous f₂ := hf'.continuous_deriv_one
  have hEq (y : ℝ) (hy : y ∈ [[ell,h]]) : V y = V₀ y := by
    unfold V V₀
    apply intervalIntegral.integral_congr
    intro x _
    simp only [T,f₂,helfferDbarTwice,hFlat y hy,hFlat' y hy,Complex.ofReal_one,Complex.ofReal_zero,
      mul_one,mul_zero,add_zero]
  have hSpec : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ)+(p.1 : ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have hK : ContinuousOn (fun p : ℝ × ℝ => K p.2 p.1) ([[ell,h]] ×ˢ [[a,b]]) := by
    apply hF.continuousOn.comp hSpec.continuousOn
    intro p hp
    exact hRect p.2 hp.2 p.1 hp.1
  have hCont : ContinuousOn (uncurry T) ([[ell,h]] ×ˢ [[a,b]]) := by
    have hPart := ((continuous_const (y := Complex.I)).mul
      (Complex.continuous_ofReal.comp (continuous_fst (Y := ℝ)))).mul
      (Complex.continuous_ofReal.comp (hf₂.comp (continuous_snd (X := ℝ))))
    exact hPart.continuousOn.mul hK
  have hIntLow : IntervalIntegrable V₀ volume ell q :=
    intervalIntegrable_integral_of_continuousOn_rectangle hab (hCont.mono (Set.prod_mono hLow Subset.rfl))
  have hIntUp : IntervalIntegrable V₀ volume q h :=
    intervalIntegrable_integral_of_continuousOn_rectangle hab (hCont.mono (Set.prod_mono hUp Subset.rfl))
  have hSplit : (∫ y in ell..h, V y) = (∫ y in ell..q,V y)+(∫ y in q..h,V y) := by
    rw [intervalIntegral.integral_congr hEq,
      intervalIntegral.integral_congr (fun y hy => hEq y (hLow hy)),
      intervalIntegral.integral_congr (fun y hy => hEq y (hUp hy))]
    exact (intervalIntegral.integral_add_adjacent_intervals hIntLow hIntUp).symm
  have hNorm (y : ℝ) (hy : y ∈ [[ell,q]]) : ‖V₀ y‖ ≤ L₂*(y*A y) := by
    have hy₀ : 0 ≤ y := by
      rw [uIcc_of_le hEllQ] at hy
      exact hEll.le.trans hy.1
    have hT : ContinuousOn (T y) [[a,b]] :=
      hCont.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hLow hy,hx⟩)
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    change (∫ x in a..b, ‖T y x‖) ≤ (∫ x in a..b, |f₂ x|)*(y*A y)
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hab hT.norm.intervalIntegrable
      ((hf₂.abs.mul continuous_const).intervalIntegrable _ _) fun x hx => ?_
    have hx' : x ∈ [[a,b]] := by rwa [uIcc_of_le hab]
    have h := mul_le_mul_of_nonneg_left (hBound x hx' y (hLow hy)) (mul_nonneg hy₀ (abs_nonneg (f₂ x)))
    simpa only [T,K,norm_mul,Complex.norm_I,one_mul,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy₀,
      mul_assoc,mul_left_comm,mul_comm] using h
  have hLower : ‖∫ y in ell..q, V y‖ ≤ L₂*(∫ y in ell..q, y*A y) := by
    rw [intervalIntegral.integral_congr (fun y hy => hEq y (hLow hy))]
    refine (intervalIntegral.norm_integral_le_integral_norm hEllQ).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    have hIntegrable : IntervalIntegrable (fun y => L₂*(y*A y)) volume ell q :=
      (continuousOn_const.mul (continuousOn_id.mul (hA.mono hLow))).intervalIntegrable
    exact intervalIntegral.integral_mono_on hEllQ hIntLow.norm hIntegrable
      (fun y hy => hNorm y (by rwa [uIcc_of_le hEllQ]))
  have hUpper : ‖∫ y in q..h, V y‖ ≤ L₁*((∫ y in q..h, A y)+q*A q+h*A h) := by
    have hAUp : IntervalIntegrable (fun y => |χ y| * A y) volume q h :=
      (hχ.continuous.abs.continuousOn.mul (hA.mono hUp)).intervalIntegrable
    have hZUp : IntervalIntegrable (fun y => |deriv χ y| * (0:ℝ)) volume q h := by simp
    have hChi : (∫ y in q..h, |χ y| * A y) = ∫ y in q..h, A y := by
      apply intervalIntegral.integral_congr
      intro y hy
      simp [hFlat y (hUp hy)]
    have hqFlat := hFlat q (hUp left_mem_uIcc)
    have hhFlat := hFlat h (hUp right_mem_uIcc)
    have h := norm_integral_interval_helfferDbarTwice_mul_of_holomorphic_both_edges_le_on
      hf hχ hab hQh ha hb hS (fun x hx y hy => hRect x hx y (hUp hy)) hF hAUp hZUp
      (fun x hx y hy _ => hBound x hx y (hUp hy))
      (fun _ _ y hy hc => False.elim (hc (hFlat' y (hUp hy))))
    simpa only [V,L₁,K,hChi,hqFlat,hhFlat,mul_one,abs_of_pos hq,abs_of_pos hh,mul_zero,
      intervalIntegral.integral_zero,add_zero] using h
  change ‖∫ y in ell..h, V y‖ ≤ _
  rw [hSplit]
  exact (norm_add_le _ _).trans (add_le_add hLower hUpper)

/-- The three original diagonal-trace majorants give the first
positive-section error at the lower truncation, mesoscopic splitting
height, and upper contour. -/
theorem norm_integral_deformedShiftT1_positive_contour_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b ell q h N B C₁ C₂ C₃ : ℝ} (hab : a ≤ b) (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQh : q ≤ h)
    (hN : 0 < N) (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hFlat : ∀ y ∈ [[ell,h]], χ y = 1) (hFlat' : ∀ y ∈ [[ell,h]], deriv χ y = 0)
    (hL₁ : (∫ x in a..b, |deriv f x|) ≤ B)
    (hL₂ : (∫ x in a..b, |deriv (deriv f) x|) ≤ B/q)
    {S : Set ℂ} (hS : IsOpen S)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], (x : ℂ)+(y : ℂ)*Complex.I ∈ S)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F S)
    (hPoint : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤
      C₁/Real.sqrt (N*y^3)+C₂/(N*y^2)+C₃/(y*Real.sqrt (N*q))) :
    ‖∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      B*(6*C₁/Real.sqrt (N*q)+(Real.log (q/ell)+3)*C₂/(N*q)+(Real.log (h/q)+3)*C₃/Real.sqrt (N*q)) := by
  have hq := hEll.trans_le hEllQ
  have hh := hq.trans_le hQh
  have hEllh := hEllQ.trans hQh
  let U := C₁/Real.sqrt N
  let V := C₂/N
  let W := C₃/Real.sqrt (N*q)
  let A := deformedShiftT1HeightEnvelope U V W
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hEnvelope (y : ℝ) (hy : 0 < y) :
      C₁/Real.sqrt (N*y^3)+C₂/(N*y^2)+C₃/(y*Real.sqrt (N*q)) = A y := by
    unfold A deformedShiftT1HeightEnvelope U V W
    rw [Real.sqrt_mul hN.le,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one]
    field_simp [hN.ne',hy.ne',(Real.sqrt_pos.mpr hN).ne',
      (Real.sqrt_pos.mpr (pow_pos hy 3)).ne',(Real.sqrt_pos.mpr (mul_pos hN hq)).ne']
  have hBounds (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[ell,h]]) :
      ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ A y := by
    have hy' : y ∈ Icc ell h := by rwa [← uIcc_of_le hEllh]
    have hy₀ : 0 < y := hEll.trans_le hy'.1
    exact (hPoint x hx y hy).trans_eq (hEnvelope y hy₀)
  have hNorm := norm_integral_interval_helfferDbarTwice_mul_split_le_on hf hχ hab hEll hEllQ hQh ha hb
    hFlat hFlat' hS hRect hF (continuousOn_deformedShiftT1HeightEnvelope hEll hEllh U V W) hBounds
  have hLp : 0 ≤ (∫ y in ell..q, y*A y) := intervalIntegral.integral_nonneg hEllQ fun y hy => by
    have hy₀ : 0 ≤ y := hEll.le.trans hy.1
    unfold A deformedShiftT1HeightEnvelope
    positivity
  have hUp : 0 ≤ (∫ y in q..h,A y)+q*A q+h*A h := by
    have hPos (y : ℝ) (hy : 0 ≤ y) : 0 ≤ A y := by unfold A deformedShiftT1HeightEnvelope; positivity
    exact add_nonneg (add_nonneg (intervalIntegral.integral_nonneg hQh fun y hy => hPos y (hq.le.trans hy.1))
      (mul_nonneg hq.le (hPos q hq.le))) (mul_nonneg hh.le (hPos h hh.le))
  have hLower := deformedShiftT1_lower_height_balance (V:=V) hEll hEllQ hU hW
  have hUpper := deformedShiftT1_upper_height_balance (W:=W) hq hQh hU hV
  refine hNorm.trans ((add_le_add (mul_le_mul_of_nonneg_right hL₂ hLp)
    (mul_le_mul_of_nonneg_right hL₁ hUp)).trans ?_)
  calc
    _ = B*((1/q)*(∫ y in ell..q, y*A y)+((∫ y in q..h, A y)+q*A q+h*A h)) := by ring
    _ ≤ B*((2*U/Real.sqrt q+V/q*Real.log (q/ell)+W)+
        (4*U/Real.sqrt q+3*V/q+(Real.log (h/q)+2)*W)) :=
      mul_le_mul_of_nonneg_left (add_le_add hLower hUpper) hB
    _ = _ := by
      unfold U V W
      rw [Real.sqrt_mul hN.le]
      field_simp [hN.ne',hq.ne',(Real.sqrt_pos.mpr hN).ne',(Real.sqrt_pos.mpr hq).ne']
      ring

end LevyProbe
