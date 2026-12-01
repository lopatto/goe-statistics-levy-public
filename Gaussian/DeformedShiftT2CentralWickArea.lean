module

public import Gaussian.DeformedShiftT2WickFilledBound
public import Gaussian.DeformedShiftT2ExpectedWickNative
public import Gaussian.DeformedShiftT2ClippedWickHeightProduct
public import Gaussian.DeformedShiftT2ExpectedWickCoefficientBudget
public import Gaussian.DeformedShiftT2ExpectedWickHeightRate
public import Gaussian.DeformedShiftT2ReferenceWickHolomorphy
public import Gaussian.ShiftHelfferNestedHeightBudget
public import Gaussian.DeformedShiftHolomorphicLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual finite Wick and expected-coefficient replacements are
integrated on the two signed central rectangles at the native floor. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace LevyProbe

private theorem continuousOn_deformedShiftT2ExpectedWickHeightProfile_pair
    {A t r U V W ell h : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hr : 0 < r)
    (hell : 0 < ell) :
    ContinuousOn (fun p : ℝ × ℝ => deformedShiftT2ExpectedWickHeightProfile A t r U V W p.1 p.2)
      (Icc ell h ×ˢ Icc ell h) := by
  let S := Icc ell h ×ˢ Icc ell h
  let a : ℝ × ℝ → ℝ := Prod.fst
  let v : ℝ × ℝ → ℝ := Prod.snd
  let L (y : ℝ) := y+t/(2*A)
  let R (p : ℝ × ℝ) := min (v p/2) (r/4)
  let T (p : ℝ × ℝ) := Real.sqrt (a p*v p)
  have ha : ContinuousOn a S := continuous_fst.continuousOn
  have hv : ContinuousOn v S := continuous_snd.continuousOn
  have hLa : ContinuousOn (L ∘ a) S := ha.add continuousOn_const
  have hLv : ContinuousOn (L ∘ v) S := hv.add continuousOn_const
  have hR : ContinuousOn R S := ((continuous_snd.div_const 2).min continuous_const).continuousOn
  have hT : ContinuousOn T S := Real.continuous_sqrt.comp_continuousOn (ha.mul hv)
  have hapos (p) (hp : p ∈ S) : 0 < a p := hell.trans_le hp.1.1
  have hvpos (p) (hp : p ∈ S) : 0 < v p := hell.trans_le hp.2.1
  have hLpos {y : ℝ} (hy : 0 < y) : 0 < L y := by unfold L; positivity
  have hRp (p) (hp : p ∈ S) : 0 < R p :=
    lt_min (div_pos (hvpos p hp) (by norm_num)) (by positivity)
  have hTp (p) (hp : p ∈ S) : 0 < T p := Real.sqrt_pos.mpr (mul_pos (hapos p hp) (hvpos p hp))
  have hUa : ContinuousOn (fun p => U/a p) S := continuousOn_const.div ha (fun p hp => (hapos p hp).ne')
  have hUv : ContinuousOn (fun p => U/v p) S := continuousOn_const.div hv (fun p hp => (hvpos p hp).ne')
  have h₂Ua : ContinuousOn (fun p => U/a p+2*U/v p+V) S := by
    rw [show (fun p => U/a p+2*U/v p+V) = (fun p => U/a p+2*(U/v p)+V) by
      funext p
      rw [mul_div_assoc] ]
    exact (hUa.add (hUv.const_mul 2)).add continuousOn_const
  have hF₁ : ContinuousOn (fun p => (U/a p+U/v p+V)*t^2/(L (v p)*R p*T p)) S :=
    (((hUa.add hUv).add continuousOn_const).mul_const _).div ((hLv.mul hR).mul hT)
      (fun p hp => mul_ne_zero (mul_ne_zero (hLpos (hvpos p hp)).ne' (hRp p hp).ne') (hTp p hp).ne')
  have hF₂ : ContinuousOn (fun p => (U/a p+2*U/v p+V)*W+U*t/(v p*R p)) S :=
    (h₂Ua.mul_const W).add (continuousOn_const.div (hv.mul hR)
      (fun p hp => mul_ne_zero (hvpos p hp).ne' (hRp p hp).ne'))
  have hF₃ : ContinuousOn (fun p => t+t^2/T p) S :=
    continuousOn_const.add (continuousOn_const.div hT (fun p hp => (hTp p hp).ne'))
  exact (hLa.inv₀ (fun p hp => (hLpos (hapos p hp)).ne')).mul
    (hF₁.add ((hF₂.mul hF₃).div (hLv.pow 2) (fun p hp => pow_ne_zero _ (hLpos (hvpos p hp)).ne')))

private theorem norm_deformedShiftT2Fourier_scalar_le (s : ℝ) :
    ‖Complex.I*(s:ℂ)/(2*(Real.pi:ℂ))‖ ≤ |s| := by
  rw [norm_div,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  exact div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])

private theorem native_wick_sqrt_factor {N v t : ℝ} (hN : 0 < N) (hv : 0 < v) :
    (t/N)*Real.sqrt (N/v^3) = t/Real.sqrt (N*v^3) := by
  rw [Real.sqrt_div hN.le,Real.sqrt_mul hN.le]
  have hX : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hY : 0 < Real.sqrt (v^3) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hN.ne',hX.ne',hY.ne']
  rw [Real.sq_sqrt hN.le]

-- The combined proof elaborates both nested contours and their separate native rates.
set_option maxHeartbeats 900000 in
/-- The actual Wick contraction error and the replacement of the four
expected coefficients both have positive power rates on the signed
central area, including the frequency scalar in each estimate. -/
theorem exists_eventually_deformedShiftT2_native_wick_areas_le
    {ω₁ A B V₀ : ℝ} (hω : 0 < ω₁) (hωh : 9*ω₁/5 < 1) (hA : 1 < A)
    (hB : 0 < B) (hV₀ : 0 < V₀) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let δ := ω₁/200
      let ε := N^(5*δ-1)
      let t := N^(9*ω₁/5-1)
      let h := 1/(32*A^2)
      ∀ (u : UpperEntries n) (r η₀ q : ℝ), 0 < r → r ≤ 1 →
        N^(δ-1) ≤ η₀ → N^(2*δ)*η₀ < r → RegularAt u 0 r η₀ 1 A →
        N^δ*η₀ ≤ t → t ≤ N^(-δ)*r^2 →
        (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        2*N^(4*δ-1) ≤ ε → ε ≤ q → q ≤ t → t ≤ h → N^(ω₁-1) ≤ q →
        ∀ {f χ : ℝ → ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 1 χ → Function.Even χ →
          HasCompactSupport f →
          deriv f (-(r/4)) = 0 → deriv f (r/4) = 0 →
          (∀ y ∈ [[ε,h]], χ y = 1) → (∀ y ∈ [[ε,h]], deriv χ y = 0) →
          (∫ x in (-(r/4))..(r/4), |deriv f x|) ≤ B →
          (∫ x in (-(r/4))..(r/4), |deriv (deriv f) x|) ≤ B/q →
          (∀ i : Fin n, (∫ w, (deformedShiftDeletionStatistic (gaussianFrom u t) f i w)^2
            ∂gaussianFrom u t) ≤ V₀/(N*q)) →
          ∀ s : ℝ, |s| ≤ N^δ →
            let D := Icc (-(r/4)) (r/4) ×ˢ {y : ℝ | ε ≤ |y| ∧ |y| ≤ h}
            let ψ := charFun ((gaussianFrom u t).map (centeredShiftSpectralStatistic (gaussianFrom u t) f)) s
            let g := Complex.I*(s:ℂ)/(2*(Real.pi:ℂ))
            ‖g*deformedShiftVarianceContourAreaPair f f χ D D (deformedShiftT2WickRemainderFilled u t f s)‖ ≤ C*N^(-c) ∧
            ‖g*deformedShiftVarianceContourAreaPair f f χ D D
              (fun z w => deformedShiftT2ExpectedWick u t f s z w-deformedShiftT2ReferenceWick u t z w ψ)‖ ≤ C*N^(-c) := by
  let δ := ω₁/200
  let H := 1/(16*A^2)
  let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
  have hA₀ := zero_lt_one.trans hA
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₄ : δ < 1/4 := by unfold δ; linarith only [hωh]
  have hb : 0 < b := by unfold b; exact lt_min zero_lt_one (by positivity)
  obtain ⟨K₁,hK₁,hWick⟩ := eventually_norm_deformedShiftT2WickRemainderFilled_le_native_contour hδ hδ₄ hA
  obtain ⟨K₂,hK₂,hExp⟩ := eventually_norm_deformedShiftT2ExpectedWick_sub_reference_le hδ hδ₄ hA
  obtain ⟨K₃,hK₃,D₀,hD₀,hLoop⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  let d := (2+12/b)*A+A+5
  let c₁ := 64*A^2/b
  let C₂ := 4*c₁*(2+6*b⁻¹)*(36*B*(2*A)^2)^2
  let C₃ := max (d*(K₂+4)) (Real.sqrt V₀)
  have hRate := eventually_deformedShiftT2ExpectedWick_scalar_power_le (ω:=ω₁) (C:=C₂) (K:=C₃)
    hω (by unfold C₂ c₁; positivity) (le_trans (Real.sqrt_nonneg _) (le_max_right _ _))
  have hWickExp : 2*δ+δ < ω₁ := by unfold δ; linarith only [hω]
  obtain ⟨C₁,hC₁,c,hc,hWickRate⟩ := exists_deformedShiftT2ClippedWick_nested_height_power
    (K₀:=K₁+2) hA₀ hb hB.le hδ.le hWickExp
  let c' := min c (16*δ)
  refine ⟨max C₁ 1,zero_lt_one.trans_le (le_max_right _ _),c',lt_min hc (by positivity),?_⟩
  filter_upwards [hWick,hExp,hLoop,hRate,eventually_ge_atTop (1:ℕ)] with n hWick hExp hLoop hRate hn
  obtain ⟨hn₀,hLoop⟩ := hLoop
  intro N δ' ε t h u r η₀ q hr hr₁ hη₀ hWall hReg htLo htHi hu hεLo hεq hqt hth hqLo
    f χ hf hχ hEven hfS ha hbr hFlat hFlat' hL₁ hL₂ hPhase s hs D ψ g
  let U := {z : ℂ | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0}
  have hN : 0 < N := Nat.cast_pos.mpr hn₀
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hε : 0 < ε := Real.rpow_pos_of_pos hN _
  have hq : 0 < q := hε.trans_le hεq
  have ht := hq.trans_le hqt
  have hh := ht.trans_le hth
  have hh₁ : h ≤ 1 := by unfold h; exact (div_le_one (by positivity)).2 (by nlinarith only [one_le_pow₀ hA.le (n:=2)])
  have hH : H/2 = h := by unfold H h; ring
  have hεh := hεq.trans (hqt.trans hth)
  have htR : t ≤ r^2 := htHi.trans (mul_le_of_le_one_left (sq_nonneg r)
    (by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN₁ (show -δ ≤ 0 by linarith only [hδ])))
  have hεN : N⁻¹ ≤ ε := by
    rw [← Real.rpow_neg_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hδ])
  have hab : -(r/4) ≤ r/4 := by linarith only [hr]
  have hU := isOpen_deformedShiftSchurStability_nonzero u hu ht.le
  obtain ⟨_,S,hS,hProb,hLoop⟩ := hLoop u 0 r η₀ t hr hr₁ hη₀ hWall hReg htLo htHi hu
  let z (x y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
  have hRe (x y : ℝ) : (z x y).re = x := by simp [z,Complex.mul_re]
  have hIm (x y : ℝ) : (z x y).im = y := by simp [z,Complex.mul_im]
  have hCₓ {x : ℝ} (hx : x ∈ [[-(r/4),r/4]]) : x ∈ Icc (0-r/4) (0+r/4) := by
    simpa only [uIcc_of_le hab,zero_sub,zero_add] using hx
  have hHt (x y : ℝ) (hy : |y| ∈ Icc ε h) :
      2*N^(4*δ-1) ≤ |(z x y).im| ∧ |(z x y).im| ≤ H/2 := by
    rw [hIm,hH]
    exact ⟨hεLo.trans hy.1,hy.2⟩
  have hRect (x : ℝ) (hx : x ∈ [[-(r/4),r/4]]) (y : ℝ) (hy : |y| ∈ Icc ε h) : z x y ∈ U := by
    obtain ⟨hLo,hHi⟩ := hHt x y hy
    obtain ⟨hP,_,_,_,_,_,_,_,_,_,_,hStab,_⟩ :=
      hLoop (z x y) (by rw [hRe]; exact hCₓ hx) hLo hHi
    exact ⟨abs_pos.mp hP,norm_pos_iff.mp ((half_pos hb).trans_le hStab)⟩
  let W := deformedShiftT2WickRemainderFilled u t f s
  let Q (z w : ℂ) := deformedShiftT2ExpectedWick u t f s z w-deformedShiftT2ReferenceWick u t z w ψ
  let J := deformedShiftT2PairedHeightBudget B ε q h
  let K := K₁*N^δ+2
  let K' := K₂*N^δ+2
  let V := V₀/(N*q)
  let U₀ := d*((K'+2)/N)
  let V₁ := |s| *Real.sqrt V
  let E := deformedShiftT2ClippedWickHeightProduct N t A r b K
  let E' := fun x y => c₁*deformedShiftT2ExpectedWickHeightProfile A t r U₀ V₁ b⁻¹ x y
  have hK : 0 ≤ K := by unfold K; positivity
  have hK' : 0 ≤ K' := by unfold K'; positivity
  have hU₀ : 0 ≤ U₀ := by unfold U₀ d; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hV₁ : 0 ≤ V₁ := by unfold V₁; positivity
  have hEC : ContinuousOn (fun p : ℝ × ℝ => E p.1 p.2) (Icc ε h ×ˢ Icc ε h) :=
    continuousOn_deformedShiftT2ClippedWickHeightProduct hN ht hA₀ hr hε hεh
  have hEC' : ContinuousOn (fun p : ℝ × ℝ => E' p.1 p.2) (Icc ε h ×ˢ Icc ε h) :=
    (continuousOn_deformedShiftT2ExpectedWickHeightProfile_pair hA₀ ht.le hr hε).const_mul c₁
  have hWdiff : DifferentiableOn ℂ (fun p : ℂ × ℂ => W p.1 p.2) (U ×ˢ {w : ℂ | w.im ≠ 0}) := by
    exact (differentiableOn_deformedShiftT2WickRemainderFilled hn₀ u hu ht hf.continuous.measurable s).mono
      (fun _ hp => ⟨hp.1.1,hp.2,hp.1.2⟩)
  let S := U ×ˢ {w : ℂ | w.im ≠ 0}
  have hQC : DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftT2ExpectedWick u t f s p.1 p.2) S :=
    (differentiableOn_deformedShiftT2ExpectedWick hn₀ u hu ht f s).mono (fun _ (hp : _ ∈ S) => ⟨hp.1.1,hp.2,hp.1.2⟩)
  have hQR : DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftT2ReferenceWick u t p.1 p.2 ψ) S :=
    (differentiableOn_deformedShiftT2ReferenceWick hn₀ u hu ht ψ).mono (fun _ (hp : _ ∈ S) => ⟨hp.1.1,hp.2⟩)
  have hQdiff : DifferentiableOn ℂ (fun p : ℂ × ℂ => Q p.1 p.2) S := hQC.sub hQR
  have hP₁ (x : ℝ) (hx : x ∈ [[-(r/4),r/4]]) (y : ℝ) (hy : |y| ∈ Icc ε h)
      (x' : ℝ) (hx' : x' ∈ [[-(r/4),r/4]]) (v : ℝ) (hv : |v| ∈ Icc ε h) :
      ‖W (z x y) (z x' v)‖ ≤ E |y| |v| := by
    have h := hWick u 0 r η₀ t hr hr₁ hη₀ hWall hReg htLo htHi hu f hf.continuous.measurable s
      (z x y) (z x' v) (by rw [hRe]; exact hCₓ hx) (by rw [hRe]; exact hCₓ hx')
      (hHt x y hy).1 (hHt x' v hv).1 (hHt x y hy).2 (hHt x' v hv).2
    dsimp only at h
    simp only [hIm] at h
    refine h.trans_eq ?_
    unfold E deformedShiftT2ClippedWickHeightProduct deformedShiftT2ClippedOuterEnvelope
      deformedShiftT2ClippedDerivativeEnvelope deformedShiftT2ClippedValueEnvelope
    rw [show t*(1/A)/2 = t/(2*A) by simp only [div_eq_mul_inv,mul_inv]; ring]
    rw [show 7*(t/N)*Real.sqrt (N/|v|^3)=7*t/Real.sqrt (N*|v|^3) by
      rw [mul_assoc,native_wick_sqrt_factor hN (hε.trans_le hv.1),← mul_div_assoc] ]
    simp only [K,N,b,div_eq_mul_inv,mul_inv]
    ring
  have hP₂ (x : ℝ) (hx : x ∈ [[-(r/4),r/4]]) (y : ℝ) (hy : |y| ∈ Icc ε h)
      (x' : ℝ) (hx' : x' ∈ [[-(r/4),r/4]]) (v : ℝ) (hv : |v| ∈ Icc ε h) :
      ‖Q (z x y) (z x' v)‖ ≤ E' |y| |v| := by
    have h := hExp u 0 r η₀ t hr hr₁ hη₀ hWall hReg htLo htHi hu hf.continuous hfS hV hPhase s
      (z x y) (z x' v) (by rw [hRe]; exact hCₓ hx) (by rw [hRe]; exact hCₓ hx')
      (hHt x y hy).1 (hHt x' v hv).1 (hHt x y hy).2 (hHt x' v hv).2
    dsimp only at h
    simp only [hIm] at h
    exact h.trans (deformedShiftT2ExpectedWickCoefficientEnvelope_le hA.le hb hN hK' ht.le hr
      hV₁ (hε.trans_le hy.1) (hε.trans_le hv.1))
  have hA₁ := norm_deformedShiftVarianceContourAreaPair_le_nested_height_budget hf hχ hEven hab hε hεq
    (hqt.trans hth) hB.le ha hbr hFlat hFlat' hL₁ hL₂ hU hRect hWdiff hEC
    (fun y hy v hv => deformedShiftT2ClippedWickHeightProduct_nonneg hN ht hA₀ hr hb
      (hε.trans_le hy.1) (hε.trans_le hv.1)) hP₁
  have hA₂ := norm_deformedShiftVarianceContourAreaPair_le_nested_height_budget hf hχ hEven hab hε hεq
    (hqt.trans hth) hB.le ha hbr hFlat hFlat' hL₁ hL₂ hU hRect hQdiff hEC'
    (fun y hy v hv => by
      have hy₀ := hε.trans_le hy.1
      have hv₀ := hε.trans_le hv.1
      have hR₀ : 0 ≤ min (v/2) (r/4) := le_min (by positivity) (by positivity)
      unfold E' c₁ deformedShiftT2ExpectedWickHeightProfile
      dsimp only
      positivity) hP₂
  have hδN : 1 ≤ N^δ := Real.one_le_rpow hN₁ hδ.le
  have hKcap (K : ℝ) : K*N^δ+2 ≤ (K+2)*N^δ := by
    have h := mul_le_mul_of_nonneg_left hδN (by norm_num : (0:ℝ) ≤ 2)
    linarith only [h]
  have hd : 0 ≤ d := by unfold d; positivity
  have hUcap : U₀ ≤ C₃*N^(δ-1) := by
    have h' : K'+2 ≤ (K₂+4)*N^δ := by
      unfold K'
      have hFour := mul_le_mul_of_nonneg_left hδN (by norm_num : (0:ℝ) ≤ 4)
      linarith only [hFour]
    calc
      _ = (d*(K'+2))/N := by unfold U₀; ring
      _ ≤ (d*((K₂+4)*N^δ))/N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h' hd) hN.le
      _ = (d*(K₂+4))*N^(δ-1) := by rw [Real.rpow_sub hN,Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hVcap : V₁ ≤ C₃*|s| /Real.sqrt (N*q) := by
    unfold V₁ V
    rw [Real.sqrt_div hV₀.le]
    calc
      _ = Real.sqrt V₀*|s| /Real.sqrt (N*q) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)) (by positivity)
  have hSc : ‖g‖ ≤ |s| := norm_deformedShiftT2Fourier_scalar_le s
  have hJG (F : ℂ → ℂ → ℂ) (D' : ℝ) (hF : ‖deformedShiftVarianceContourAreaPair f f χ D D F‖ ≤ D') :
      ‖g*deformedShiftVarianceContourAreaPair f f χ D D F‖ ≤ |s| *D' := by
    rw [norm_mul]
    exact mul_le_mul hSc hF (norm_nonneg _) (abs_nonneg _)
  have hWB := hJG W _ hA₁
  have hQB := hJG Q _ hA₂
  have hWPower := hWickRate (N:=N) (K:=K) (t:=t) (r:=r) (ell:=ε) (q:=q) (h:=h) (s:=s)
    hN₁ hr htR hK (hKcap K₁) hs hεN hεq hqt hth hh₁ hqLo
  let P := deformedShiftT2ExpectedWickHeightProfile A t r U₀ V₁ b⁻¹
  have hPC := continuousOn_deformedShiftT2ExpectedWickHeightProfile_pair
    (U:=U₀) (V:=V₁) (W:=b⁻¹) (h:=h) hA₀ ht.le hr hε
  have hIp (a : ℝ) (ha : a ∈ Icc ε h) : J (E' a) = c₁*J (P a) :=
    deformedShiftT2PairedHeightBudget_const_mul hεq (hqt.trans hth)
      (hPC.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hv => ⟨ha,hv⟩))
  have hJp := deformedShiftT2ExpectedWick_paired_height_continuous_and_le hB.le hA.le hr htR
    hε hεq hqt hth hh₁ hU₀ hV₁ (inv_nonneg.mpr hb.le)
  have hEp : J (fun a => J (E' a)) = c₁*J (fun a => J (P a)) := by
    refine (deformedShiftT2PairedHeightBudget_congrOn hεq (hqt.trans hth) (fun a ha => hIp a ha)).trans ?_
    exact deformedShiftT2PairedHeightBudget_const_mul hεq (hqt.trans hth) hJp.1
  have hQB' : ‖g*deformedShiftVarianceContourAreaPair f f χ D D Q‖ ≤ N^(-16*δ) := by
    refine hQB.trans ?_
    change |s| *(4*J (fun a => J (E' a))) ≤ _
    rw [hEp]
    let L := 1+Real.log (h/ε)
    let F := U₀*(1/q+Real.sqrt t/(q*Real.sqrt ε))+V₁*(Real.sqrt t/Real.sqrt q)
    calc
      _ ≤ |s| *(4*(c₁*((2+6*b⁻¹)*(36*B*(2*A)^2*L)^2*F))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hJp.2 (by unfold c₁; positivity)) (by norm_num)) (abs_nonneg _)
      _ = C₂*|s| *L^2*F := by unfold C₂; ring
      _ ≤ _ := hRate q t h U₀ V₁ s hqLo hεq (hqt.trans hth) hh₁ ht.le le_rfl hU₀ hUcap hV₁ hVcap hs
  refine ⟨?_,?_⟩
  · calc
      _ ≤ |s| *(4*J (fun a => J (E a))) := hWB
      _ = 4*|s| *J (fun a => J (E a)) := by ring
      _ ≤ C₁*N^(-c) := hWPower
      _ ≤ _ := mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hN₁
        (neg_le_neg (min_le_left _ _))) (Real.rpow_nonneg hN.le _) (le_trans hC₁.le (le_max_left _ _))
  · exact hQB'.trans (by
      have h := mul_le_mul (le_max_right C₁ 1) (Real.rpow_le_rpow_of_exponent_le hN₁
        (neg_le_neg (min_le_right c (16*δ)))) (Real.rpow_nonneg hN.le _)
        (zero_le_one.trans (le_max_right C₁ 1))
      rw [show (-16)*δ = -(16*δ) by ring]
      simpa only [one_mul,c'] using h)

end LevyProbe
