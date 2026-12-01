module

public import Gaussian.DeformedShiftT2ExpectedWickHeightCosts
public import Gaussian.DeformedShiftT2PairedHeightComposition

/-! The two-dimensional height cost of replacing the expected Wick coefficients. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- Scalar majorant of the expected-to-free Wick replacement, with `U`
the resolvent-law error, `V` the phase error and `W` the stability constant. -/
def deformedShiftT2ExpectedWickHeightProfile (A t r U V W a v : ℝ) : ℝ :=
  let L (y : ℝ) := y+t/(2*A)
  let R := min (v/2) (r/4)
  (L a)⁻¹*((U/a+U/v+V)*t^2/((L v)*R*Real.sqrt (a*v))+
    ((U/a+2*U/v+V)*W+U*t/(v*R))*(t+t^2/Real.sqrt (a*v))/(L v)^2)

/-- The exact scalar double height cost pays only the two stated power
reserves and the square of the logarithmic contour factor. -/
theorem deformedShiftT2ExpectedWick_paired_height_continuous_and_le
    {B A t r ell q h U V W : ℝ} (hB : 0 ≤ B) (hA : 1 ≤ A) (hr : 0 < r) (htr : t ≤ r^2)
    (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQt : q ≤ t) (hTh : t ≤ h) (hh₁ : h ≤ 1)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) :
    let J := deformedShiftT2PairedHeightBudget B ell q h
    let C := 36*B*(2*A)^2*(1+Real.log (h/ell))
    ContinuousOn (fun a => J (deformedShiftT2ExpectedWickHeightProfile A t r U V W a)) (Icc ell h) ∧
    J (fun a => J (deformedShiftT2ExpectedWickHeightProfile A t r U V W a)) ≤
      (2+6*W)*C^2*(U*(1/q+Real.sqrt t/(q*Real.sqrt ell))+V*(Real.sqrt t/Real.sqrt q)) := by
  intro J C
  let L (y : ℝ) := y+t/(2*A)
  let R (y : ℝ) := min (y/2) (r/4)
  let P := deformedShiftT2ExpectedWickHeightProfile A t r U V W
  let T := Real.sqrt t
  let Q := Real.sqrt q
  let E := Real.sqrt ell
  let A₀ (y : ℝ) := (L y)⁻¹
  let Ah (y : ℝ) := (L y)⁻¹*(Real.sqrt y)⁻¹
  let A₁ (y : ℝ) := (L y)⁻¹*y⁻¹
  let A₁h (y : ℝ) := (L y)⁻¹*(y*Real.sqrt y)⁻¹
  let DA (y : ℝ) := (L y)⁻¹*(R y)⁻¹*(Real.sqrt y)⁻¹
  let DB (y : ℝ) := (L y)⁻¹*(R y)⁻¹*(y*Real.sqrt y)⁻¹
  let B₀ (y : ℝ) := (L y)⁻¹^2
  let Bh (y : ℝ) := (L y)⁻¹^2*(Real.sqrt y)⁻¹
  let B₁ (y : ℝ) := (L y)⁻¹^2*y⁻¹
  let B₁h (y : ℝ) := (L y)⁻¹^2*(y*Real.sqrt y)⁻¹
  let CA (y : ℝ) := (L y)⁻¹^2*(R y)⁻¹*y⁻¹
  let CB (y : ℝ) := (L y)⁻¹^2*(R y)⁻¹*(y*Real.sqrt y)⁻¹
  let f : Fin 11 → ℝ → ℝ := ![A₁h,Ah,Ah,A₁,A₁h,A₀,Ah,A₀,Ah,A₀,Ah]
  let g : Fin 11 → ℝ → ℝ := ![DA,DB,DA,B₀,Bh,B₁,B₁h,B₀,Bh,CA,CB]
  let w : Fin 11 → ℝ := ![t^2*U,t^2*U,t^2*V,t*U*W,t^2*U*W,2*t*U*W,2*t^2*U*W,t*V*W,t^2*V*W,t^2*U,t^3*U]
  let capF : Fin 11 → ℝ := ![C/(t*Q),C/T,C/T,C/t,C/(t*Q),C,C/T,C,C/T,C,C/T]
  let capG : Fin 11 → ℝ := ![C/(t*Q),C/(t*q*E),C/(t*Q),C/t,C/(t*T),C/t^2,C/(t^2*Q),C/t,C/(t*T),C/(t^2*q),C/(t^2*q*E)]
  have hq := hEll.trans_le hEllQ
  have ht := hq.trans_le hQt
  have hQh := hQt.trans hTh
  have hT : 0 < T := Real.sqrt_pos.mpr ht
  have hQ : 0 < Q := Real.sqrt_pos.mpr hq
  have hE : 0 < E := Real.sqrt_pos.mpr hEll
  have hQT : Q ≤ T := Real.sqrt_le_sqrt hQt
  have hT₂ : T^2 = t := Real.sq_sqrt ht.le
  have hQ₂ : Q^2 = q := Real.sq_sqrt hq.le
  have hA₀ := zero_lt_one.trans_le hA
  have hLog : 0 ≤ Real.log (h/ell) := Real.log_nonneg ((one_le_div₀ hEll).mpr (hEllQ.trans hQh))
  have hC : 0 ≤ C := by unfold C; positivity
  have hPos (y : ℝ) (hy : y ∈ Icc ell h) : 0 < y := hEll.trans_le hy.1
  have hLpos (y : ℝ) (hy : y ∈ Icc ell h) : 0 < L y := add_pos (hPos y hy) (by positivity)
  have hRpos (y : ℝ) (hy : y ∈ Icc ell h) : 0 < R y := lt_min (div_pos (hPos y hy) (by norm_num)) (by positivity)
  have hLC : ContinuousOn (fun y => (L y)⁻¹) (Icc ell h) :=
    (continuousOn_id.add continuousOn_const).inv₀ fun y hy => (hLpos y hy).ne'
  have hRC : ContinuousOn (fun y => (R y)⁻¹) (Icc ell h) :=
    (((continuous_id.div_const 2).min continuous_const).continuousOn).inv₀ fun y hy => (hRpos y hy).ne'
  have hsC : ContinuousOn (fun y : ℝ => (Real.sqrt y)⁻¹) (Icc ell h) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun y hy => (Real.sqrt_pos.mpr (hPos y hy)).ne'
  have hpC : ContinuousOn (fun y : ℝ => y⁻¹) (Icc ell h) := continuousOn_id.inv₀ fun y hy => (hPos y hy).ne'
  have hp₁C : ContinuousOn (fun y : ℝ => (y*Real.sqrt y)⁻¹) (Icc ell h) :=
    (continuousOn_id.mul Real.continuous_sqrt.continuousOn).inv₀ fun y hy =>
      (mul_pos (hPos y hy) (Real.sqrt_pos.mpr (hPos y hy))).ne'
  have hf (i : Fin 11) : ContinuousOn (f i) (Icc ell h) := by
    fin_cases i <;> first | exact hLC | exact hLC.mul hsC | exact hLC.mul hpC | exact hLC.mul hp₁C
  have hg (i : Fin 11) : ContinuousOn (g i) (Icc ell h) := by
    fin_cases i <;> first
      | exact (hLC.mul hRC).mul hsC
      | exact (hLC.mul hRC).mul hp₁C
      | exact hLC.pow 2
      | exact (hLC.pow 2).mul hsC
      | exact (hLC.pow 2).mul hpC
      | exact (hLC.pow 2).mul hp₁C
      | exact ((hLC.pow 2).mul hRC).mul hpC
      | exact ((hLC.pow 2).mul hRC).mul hp₁C
  have hFn (i : Fin 11) (y : ℝ) (hy : y ∈ Icc ell h) : 0 ≤ f i y := by
    have hY := (hPos y hy).le
    have hL := (hLpos y hy).le
    fin_cases i <;> first
      | exact (show 0 ≤ A₀ y by unfold A₀; positivity)
      | exact (show 0 ≤ Ah y by unfold Ah; positivity)
      | exact (show 0 ≤ A₁ y by unfold A₁; positivity)
      | exact (show 0 ≤ A₁h y by unfold A₁h; positivity)
  have hGn (i : Fin 11) (y : ℝ) (hy : y ∈ Icc ell h) : 0 ≤ g i y := by
    have hY := (hPos y hy).le
    have hL := (hLpos y hy).le
    have hR := (hRpos y hy).le
    fin_cases i <;> first
      | exact (show 0 ≤ DA y by unfold DA; positivity)
      | exact (show 0 ≤ DB y by unfold DB; positivity)
      | exact (show 0 ≤ B₀ y by unfold B₀; positivity)
      | exact (show 0 ≤ Bh y by unfold Bh; positivity)
      | exact (show 0 ≤ B₁ y by unfold B₁; positivity)
      | exact (show 0 ≤ B₁h y by unfold B₁h; positivity)
      | exact (show 0 ≤ CA y by unfold CA; positivity)
      | exact (show 0 ≤ CB y by unfold CB; positivity)
  have hw (i : Fin 11) : 0 ≤ w i := by
    fin_cases i <;> first
      | exact (show 0 ≤ t^2*U by positivity)
      | exact (show 0 ≤ t^2*V by positivity)
      | exact (show 0 ≤ t*U*W by positivity)
      | exact (show 0 ≤ t^2*U*W by positivity)
      | exact (show 0 ≤ 2*t*U*W by positivity)
      | exact (show 0 ≤ 2*t^2*U*W by positivity)
      | exact (show 0 ≤ t*V*W by positivity)
      | exact (show 0 ≤ t^2*V*W by positivity)
      | exact (show 0 ≤ t^3*U by positivity)
  have hProfile (a v : ℝ) (ha : a ∈ Icc ell h) (hv : v ∈ Icc ell h) :
      P a v = ∑ i : Fin 11, (w i*f i a)*g i v := by
    simp only [P,deformedShiftT2ExpectedWickHeightProfile,L,R,w,f,g,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,A₀,Ah,A₁,A₁h,DA,DB,B₀,Bh,B₁,B₁h,CA,CB,add_zero]
    rw [Real.sqrt_mul (hPos a ha).le]
    simp only [div_eq_mul_inv,mul_inv,inv_pow]
    ring
  have hInner (a : ℝ) (ha : a ∈ Icc ell h) : J (P a) = ∑ i : Fin 11, (w i*f i a)*J (g i) := by
    calc
      _ = J (fun v => ∑ i : Fin 11, (w i*f i a)*g i v) :=
        deformedShiftT2PairedHeightBudget_congrOn hEllQ hQh (fun v hv => hProfile a v ha hv)
      _ = ∑ i : Fin 11, J (fun v => (w i*f i a)*g i v) :=
        deformedShiftT2PairedHeightBudget_finset_sum hEllQ hQh Finset.univ
          (fun i v => (w i*f i a)*g i v) (fun i _ => continuousOn_const.mul (hg i))
      _ = _ := Finset.sum_congr rfl fun i _ =>
        deformedShiftT2PairedHeightBudget_const_mul hEllQ hQh (hg i)
  have hCont : ContinuousOn (fun a => J (P a)) (Icc ell h) :=
    (continuousOn_finsetSum Finset.univ fun i _ =>
      (continuousOn_const.mul (hf i)).mul (continuousOn_const (c:=J (g i)))).congr hInner
  have hComposition : J (fun a => J (P a)) = ∑ i : Fin 11, w i*J (f i)*J (g i) := by
    calc
      _ = J (fun a => J (fun v => ∑ i : Fin 11, (w i*f i a)*g i v)) := by
        apply deformedShiftT2PairedHeightBudget_congrOn hEllQ hQh
        intro a ha
        exact deformedShiftT2PairedHeightBudget_congrOn hEllQ hQh (fun v hv => hProfile a v ha hv)
      _ = ∑ i : Fin 11, J (fun a => w i*f i a)*J (g i) := by
        exact deformedShiftT2PairedHeightBudget_compose_separable hEllQ hQh Finset.univ
          (fun i a => w i*f i a) g (fun i _ => continuousOn_const.mul (hf i)) (fun i _ => hg i)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        exact congrArg (fun x : ℝ => x*J (g i))
          (deformedShiftT2PairedHeightBudget_const_mul hEllQ hQh (hf i))
  obtain ⟨hA0,hAh,hA1,hA1h,hDA,hDB,hB0,hBh,hB1,hB1h,hCA,hCB⟩ :=
    deformedShiftT2ExpectedWick_height_costs hB hA hr htr hEll hEllQ hQt hTh hh₁
  have hFcost (i : Fin 11) : J (f i) ≤ capF i := by
    fin_cases i <;> first | exact hA0 | exact hAh | exact hA1 | exact hA1h
  have hGcost (i : Fin 11) : J (g i) ≤ capG i := by
    fin_cases i <;> first
      | exact hDA
      | exact hDB
      | exact hB0
      | exact hBh
      | exact hB1
      | exact hB1h
      | exact hCA
      | exact hCB
  have hJnonneg (f : ℝ → ℝ) (hf : ContinuousOn f (Icc ell h)) (hn : ∀ y ∈ Icc ell h, 0 ≤ f y) :
      0 ≤ J f := by
    have he : J (fun _ => (0:ℝ)) = 0 := by simp [J,deformedShiftT2PairedHeightBudget]
    rw [← he]
    exact deformedShiftT2PairedHeightBudget_monoOn hB hEll hEllQ hQh continuousOn_const hf hn
  have hCaps : (∑ i : Fin 11, w i*J (f i)*J (g i)) ≤ ∑ i : Fin 11, w i*capF i*capG i := by
    apply Finset.sum_le_sum
    intro i hi
    have hF := hJnonneg (f i) (hf i) (hFn i)
    have hG := hJnonneg (g i) (hg i) (hGn i)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hFcost i) (hw i)) (hGcost i) hG
      (mul_nonneg (hw i) (hF.trans (hFcost i)))
  have hScalar : (∑ i : Fin 11, w i*capF i*capG i) =
      C^2*(U*(2/q+2*T/(q*E)+3*W/t+3*W/(T*Q))+V*(T/Q+2*W)) := by
    simp only [w,capF,capG,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
    rw [← hT₂,← hQ₂]
    field_simp [hT.ne',hQ.ne',hE.ne']
    ring
  have hQprod : q ≤ T*Q := by rw [← hQ₂,pow_two]; exact mul_le_mul_of_nonneg_right hQT hQ.le
  have hQT₁ : 1 ≤ T/Q := (one_le_div₀ hQ).mpr hQT
  have hW₁ : 3*W/t ≤ 3*W/q := div_le_div_of_nonneg_left (by positivity) hq hQt
  have hW₂ : 3*W/(T*Q) ≤ 3*W/q := div_le_div_of_nonneg_left (by positivity) hq hQprod
  have hX₀ : 0 ≤ 1/q+T/(q*E) := by positivity
  have hX : 2/q+2*T/(q*E)+3*W/t+3*W/(T*Q) ≤ (2+6*W)*(1/q+T/(q*E)) := by
    calc
      _ ≤ 2/q+2*T/(q*E)+3*W/q+3*W/q := add_le_add (add_le_add le_rfl hW₁) hW₂
      _ = 2*(1/q+T/(q*E))+(6*W)*(1/q) := by simp only [div_eq_mul_inv]; ring
      _ ≤ 2*(1/q+T/(q*E))+(6*W)*(1/q+T/(q*E)) := add_le_add_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)) _
      _ = _ := by ring
  have hY : T/Q+2*W ≤ (2+6*W)*(T/Q) := by
    calc
      _ ≤ T/Q+(2*W)*(T/Q) := by
        exact add_le_add_right (le_mul_of_one_le_right (by positivity) hQT₁) _
      _ = (1+2*W)*(T/Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hW]) (by positivity)
  refine ⟨hCont,?_⟩
  rw [hComposition]
  refine hCaps.trans (hScalar.le.trans ?_)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hX hU) (mul_le_mul_of_nonneg_left hY hV)) (sq_nonneg C)).trans_eq
    (by change C^2*(U*((2+6*W)*(1/q+T/(q*E)))+V*((2+6*W)*(T/Q))) =
      (2+6*W)*C^2*(U*(1/q+T/(q*E))+V*(T/Q)); ring)

/-- The scalar bound in the original paired height functional notation. -/
theorem deformedShiftT2ExpectedWick_paired_height_budget
    {B A t r ell q h U V W : ℝ} (hB : 0 ≤ B) (hA : 1 ≤ A) (hr : 0 < r) (htr : t ≤ r^2)
    (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQt : q ≤ t) (hTh : t ≤ h) (hh₁ : h ≤ 1)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) :
    let J := deformedShiftT2PairedHeightBudget B ell q h
    let C := 36*B*(2*A)^2*(1+Real.log (h/ell))
    J (fun a => J (deformedShiftT2ExpectedWickHeightProfile A t r U V W a)) ≤
      (2+6*W)*C^2*(U*(1/q+Real.sqrt t/(q*Real.sqrt ell))+V*(Real.sqrt t/Real.sqrt q)) :=
  (deformedShiftT2ExpectedWick_paired_height_continuous_and_le
    hB hA hr htr hEll hEllQ hQt hTh hh₁ hU hV hW).2

end LevyProbe
