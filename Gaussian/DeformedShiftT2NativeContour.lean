module

public import Gaussian.DeformedShiftT2DeletionKernel
public import Gaussian.DeformedShiftT2NestedEnvelope
public import Gaussian.DeformedShiftT2NativeContourCoefficients
public import Gaussian.DeformedShiftT2PaddedPreimagePower
public import Gaussian.DeformedShiftRaisedContourHeight
public import Gaussian.DeformedShiftHolomorphicLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact native central T2 deletion contour and its source power bound. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Interval NNReal Topology

namespace LevyProbe

set_option maxHeartbeats 650000 in
/-- The native joint deletion kernel's measured contour estimate yields
a negative power at the original two source clocks. The analytic
premises concern the exact kernel, including its expected loop factor. -/
theorem exists_eventually_deformedShiftT2_native_contours_le_above_floor_of_joint
    {δ ω₁ σ A B : ℝ} (hδ : 0 < δ) (hω : 0 < ω₁) (hω₃ : 9*ω₁/5 < 1)
    (hσ : 0 ≤ σ) (hReserve : 3*δ+σ < ω₁/10) (hA : 1 < A) (hB : 0 ≤ B)
    (hJoint : ∀ (n : ℕ) (u : UpperEntries n) (t : ℝ), 0 ≤ t →
      (∀ j k, j ≠ k → symmetricFill u j k = 0) → ∀ (f : ℝ → ℝ), Measurable f → ∀ s : ℝ,
        DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftT2DeletionKernel u t f s p.1 p.2)
          {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t p.1 ≠ 0})
    (hConj : ∀ (n : ℕ) (u : UpperEntries n) (t : ℝ), 0 ≤ t →
      (∀ j k, j ≠ k → symmetricFill u j k = 0) → ∀ (f : ℝ → ℝ), Measurable f → ∀ s : ℝ,
        ∀ z v : ℂ, z.im ≠ 0 → v.im ≠ 0 →
          deformedShiftT2DeletionKernel u t f s (conj z) (conj v) =
            conj (deformedShiftT2DeletionKernel u t f (-s) z v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let q := (Real.toNNReal (M^(ω₁-1)/(N/M)):ℝ)
      let ell₀ := 2*N^(4*δ-1)
      let t := N^(9*ω₁/5-1)
      let h := 1/(32*A^2)
      0 < ell₀ ∧ ell₀ ≤ q ∧ q ≤ t ∧ t ≤ h ∧
      ∀ ell : ℝ, ell₀ ≤ ell → ell ≤ q →
      ∀ (u : UpperEntries n) (E₀ r η₀ : ℝ),
        0 < r → r ≤ 1 → N^(δ-1) ≤ η₀ → N^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → N^δ*η₀ ≤ t → t ≤ N^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ (f χ : ℝ → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 1 χ → (∀ y, χ (-y) = χ y) →
        let a := E₀-r/4
        let b := E₀+r/4
        (deriv f a = 0) → (deriv f b = 0) →
        (∀ y ∈ [[ell,h]], χ y = 1) → (∀ y ∈ [[ell,h]], deriv χ y = 0) →
        (∫ x in a..b, |deriv f x|) ≤ B → (∫ x in a..b, |deriv (deriv f) x|) ≤ B/q →
        ∀ s : ℝ, |s| ≤ N^σ →
          let H (z : ℂ) := helfferDbarTwiceTwoSignIntegral f χ a b ell h (deformedShiftT2DeletionKernel u t f s z)
          ‖(Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*helfferDbarTwiceTwoSignIntegral f χ a b ell h H‖ ≤ N^(-c) := by
  let H₀ : ℝ := 1/(16*A^2)
  let h₀ : ℝ := 1/(32*A^2)
  let b₀ : ℝ := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
  have hA₀ := zero_lt_one.trans hA
  have hb₀ : 0 < b₀ := by unfold b₀; positivity
  have hh₀ : 0 < h₀ := by unfold h₀; positivity
  have hh₁ : h₀ ≤ 1 := by
    unfold h₀
    exact (div_le_one (by positivity)).2 (by nlinarith only [one_le_pow₀ hA.le (n:=2)])
  have hδ₄ : δ < 1/4 := by linarith only [hReserve,hσ,hω₃]
  obtain ⟨W,hW,Cₐ,Cᵦ,hCₐ,hCᵦ,hPoint⟩ :=
    eventually_norm_deformedShift_T2_deletionResidual_le_native_contour hδ hδ₄ hA
  obtain ⟨_,_,_,_,hLoop⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  obtain ⟨K₀,U₀,V₀,R₀,hK₀,hU₀,hV₀,hR₀,hCoeff⟩ := exists_deformedShiftT2_native_contour_coefficients
    hA₀.le hb₀ hW.le (zero_le_one.trans hCₐ) (zero_le_one.trans hCᵦ)
  obtain ⟨c,hc,hPower⟩ := exists_eventually_deformedShiftT2_nativePreimage_remainder_power (B:=B)
    hω hδ.le hσ hReserve hA₀.le hK₀ hU₀ hV₀ hR₀
  have hTC : Tendsto (fun n : ℕ => (n:ℝ)^(9*ω₁/5-1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hω₃)).comp tendsto_natCast_atTop_atTop
    change Tendsto (fun n : ℕ => (n:ℝ)^(-(1-9*ω₁/5))) atTop (𝓝 0) at h
    simpa only [neg_sub] using h
  refine ⟨c,hc,?_⟩
  filter_upwards [hPoint,hLoop,hPower,hTC.eventually (Iic_mem_nhds hh₀)] with n hPoint hLoop hPower hTh
  intro N M q ell₀ t h
  obtain ⟨hEll₀,hEll₀q,hqt,hPower⟩ := hPower
  have hTh' : t ≤ h := hTh
  refine ⟨hEll₀,hEll₀q,hqt,hTh',?_⟩
  intro ell hLower hEllq
  have hEll := hEll₀.trans_le hLower
  have hEllh := hEllq.trans (hqt.trans hTh')
  intro u E₀ r η₀ hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu f χ hf hχ hEven a b ha hb hFlat hFlat' hL₁ hL₂ s hs H
  have hab : a ≤ b := by unfold a b; linarith only [hr]
  have hH : h = H₀/2 := by unfold h H₀; ring
  obtain ⟨hn,hLoop⟩ := hLoop
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  obtain ⟨ht,G,hG,hProb,hLoop⟩ := hLoop u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu
  let S : Set ℂ := {z | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0}
  have hS : IsOpen S := isOpen_deformedShiftSchurStability_nonzero u hu ht.le
  let xy (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I
  have hXY (x y : ℝ) (hx : x ∈ [[a,b]]) (hy : y ∈ [[ell,h]])
      (z : ℂ) (hz : z ∈ ({xy x y,conj (xy x y)} : Set ℂ)) :
      z.re ∈ Icc a b ∧ ell ≤ |z.im| ∧ |z.im| ≤ H₀/2 ∧ |z.im| = y := by
    rw [uIcc_of_le hab] at hx
    rw [uIcc_of_le hEllh] at hy
    have hIm : (xy x y).im = y := by simp [xy,Complex.mul_im]
    have hRe : (xy x y).re = x := by simp [xy,Complex.mul_re]
    have hAbs : |(xy x y).im| = y := by rw [hIm,abs_of_pos (hEll.trans_le hy.1)]
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · rw [hRe,hAbs,← hH]; exact ⟨hx,hy.1,hy.2,rfl⟩
    · rw [Complex.conj_re,Complex.conj_im,abs_neg,hRe,hAbs,← hH]; exact ⟨hx,hy.1,hy.2,rfl⟩
  have hRoom (x y : ℝ) (hx : x ∈ [[a,b]]) (hy : y ∈ [[ell,h]])
      (z : ℂ) (hz : z ∈ ({xy x y,conj (xy x y)} : Set ℂ)) : z ∈ S := by
    obtain ⟨hRe,hLo,hHi,_⟩ := hXY x y hx hy z hz
    obtain ⟨ha₀,_,_,_,_,_,_,_,_,_,_,hStable,_⟩ := hLoop z hRe (hLower.trans hLo) hHi
    exact ⟨abs_pos.mp ha₀,norm_pos_iff.mp ((half_pos hb₀).trans_le hStable)⟩
  have hRect (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[ell,h]]) :
      xy x y ∈ S ∧ conj (xy x y) ∈ S :=
    ⟨hRoom x y hx hy _ (by simp),hRoom x y hx hy _ (by simp)⟩
  have hHol (p : ℝ) (_ : p ∈ ({s,-s} : Set ℝ)) :
      DifferentiableOn ℂ (fun w : ℂ × ℂ => deformedShiftT2DeletionKernel u t f p w.1 w.2)
        (S ×ˢ {v : ℂ | v.im ≠ 0}) := (hJoint n u t ht.le hu f hf.continuous.measurable p).mono
    (fun _ hw => ⟨hw.1.1,hw.2,hw.1.2⟩)
  have hReflect := hConj n u t ht.le hu f hf.continuous.measurable
  let K := W*N^δ+2
  let Bₐ := 4*A*Cₐ*(K+1)
  let Bᵦ := Cᵦ*(K+3)
  let C := 4*A*Cₐ*(K+1)/(b₀/2)
  let U := Bₐ*Bᵦ
  let V := 8*Bₐ^2*b₀⁻¹
  let R := 8*Bₐ^2*(7+Bᵦ)
  obtain ⟨hC,hU,hV,hR,hCpow,hUpow,hVpow,hRpow⟩ := hCoeff hN₁ hδ.le
  have hPoint' (p : ℝ) (_ : p ∈ ({s,-s} : Set ℝ)) (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ)
      (hy : y ∈ [[ell,h]]) (z : ℂ) (hz : z ∈ ({xy x y,conj (xy x y)} : Set ℂ))
      (v : ℝ) (hv : v ∈ [[a,b]]) (j : ℝ) (hj : j ∈ [[ell,h]]) :
      let L := j+t/(2*A)
      ‖deformedShiftT2DeletionKernel u t f p z (xy v j)‖ ≤ C*deformedShiftT2OuterHeightEnvelope N t A y*
        (U*t/(L*j^2)+V/(L*j)+R*t/(Real.sqrt N*L*j^((5:ℝ)/2))) := by
    intro L
    obtain ⟨hzRe,hzLo,hzHi,hzY⟩ := hXY x y hx hy z hz
    obtain ⟨hvRe,hvLo,hvHi,hvJ⟩ := hXY v j hv hj (xy v j) (by simp)
    have hJ : 0 < j := by rw [uIcc_of_le hEllh] at hj; exact hEll.trans_le hj.1
    have h := hPoint u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu f hf.continuous.measurable
      p z (xy v j) hzRe hvRe (hLower.trans hzLo) (hLower.trans hvLo) hzHi hvHi
    change ‖deformedShiftT2DeletionKernel u t f p z (xy v j)‖ ≤ _ at h
    rw [hzY,hvJ] at h
    refine h.trans_eq ?_
    have hL (y : ℝ) : y+t*(1/A)/2 = y+t/(2*A) := by ring
    have hJpow : j*Real.sqrt (N*j^3) = Real.sqrt N*j^((5:ℝ)/2) := by
      rw [Real.sqrt_mul hN.le,Real.sqrt_eq_rpow (x := j^3),← Real.rpow_natCast,← Real.rpow_mul hJ.le]
      nth_rw 1 [← Real.rpow_one j]
      rw [mul_left_comm,← Real.rpow_add hJ]
      congr 2
      norm_num
    unfold deformedShiftT2OuterHeightEnvelope deformedShiftSchurScale
    rw [hL,hL,show (j+t/(2*A))*j*Real.sqrt (N*j^3) = Real.sqrt N*(j+t/(2*A))*j^((5:ℝ)/2) by
      rw [mul_assoc,hJpow]; ring]
  have hAll := norm_deformedShiftT2_nested_envelope_le hf hχ hEven hab hEll hEllq hqt hTh' hN hA₀
    hB hC hU hV hR ha hb hFlat hFlat' hL₁ hL₂ hS hRect hHol hReflect hPoint'
  let E := (2*A*B^2*|s| * (4*C/(2*Real.pi)))*Real.sqrt (t/N)*(10*A+4+Real.log (h/t))
  have hE : 0 ≤ E := by
    have hLog := Real.log_nonneg ((one_le_div ht).mpr hTh')
    unfold E
    positivity
  have hMonotone := mul_le_mul_of_nonneg_left
    (deformedShiftT2_inner_envelope_lower_height_antitone (t:=t) (h:=h) (V:=V) hN hEll₀ hLower hEllq hU hR) hE
  exact hAll.trans (hMonotone.trans (hPower h s (4*C/(2*Real.pi)) U V R hTh' hh₁ hs (by positivity) hU hV hR
    hCpow hUpow hVpow hRpow))

/-- The native joint deletion estimate at the original local-law floor. -/
theorem exists_eventually_deformedShiftT2_native_contours_le_of_joint
    {δ ω₁ σ A B : ℝ} (hδ : 0 < δ) (hω : 0 < ω₁) (hω₃ : 9*ω₁/5 < 1)
    (hσ : 0 ≤ σ) (hReserve : 3*δ+σ < ω₁/10) (hA : 1 < A) (hB : 0 ≤ B)
    (hJoint : ∀ (n : ℕ) (u : UpperEntries n) (t : ℝ), 0 ≤ t →
      (∀ j k, j ≠ k → symmetricFill u j k = 0) → ∀ (f : ℝ → ℝ), Measurable f → ∀ s : ℝ,
        DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftT2DeletionKernel u t f s p.1 p.2)
          {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t p.1 ≠ 0})
    (hConj : ∀ (n : ℕ) (u : UpperEntries n) (t : ℝ), 0 ≤ t →
      (∀ j k, j ≠ k → symmetricFill u j k = 0) → ∀ (f : ℝ → ℝ), Measurable f → ∀ s : ℝ,
        ∀ z v : ℂ, z.im ≠ 0 → v.im ≠ 0 →
          deformedShiftT2DeletionKernel u t f s (conj z) (conj v) =
            conj (deformedShiftT2DeletionKernel u t f (-s) z v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let q := (Real.toNNReal (M^(ω₁-1)/(N/M)):ℝ)
      let ell := 2*N^(4*δ-1)
      let t := N^(9*ω₁/5-1)
      let h := 1/(32*A^2)
      0 < ell ∧ ell ≤ q ∧ q ≤ t ∧ t ≤ h ∧
      ∀ (u : UpperEntries n) (E₀ r η₀ : ℝ),
        0 < r → r ≤ 1 → N^(δ-1) ≤ η₀ → N^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → N^δ*η₀ ≤ t → t ≤ N^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ (f χ : ℝ → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 1 χ → (∀ y, χ (-y) = χ y) →
        let a := E₀-r/4
        let b := E₀+r/4
        (deriv f a = 0) → (deriv f b = 0) →
        (∀ y ∈ [[ell,h]], χ y = 1) → (∀ y ∈ [[ell,h]], deriv χ y = 0) →
        (∫ x in a..b, |deriv f x|) ≤ B → (∫ x in a..b, |deriv (deriv f) x|) ≤ B/q →
        ∀ s : ℝ, |s| ≤ N^σ →
          let H (z : ℂ) := helfferDbarTwiceTwoSignIntegral f χ a b ell h (deformedShiftT2DeletionKernel u t f s z)
          ‖(Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*helfferDbarTwiceTwoSignIntegral f χ a b ell h H‖ ≤ N^(-c) := by
  obtain ⟨c,hc,h⟩ := exists_eventually_deformedShiftT2_native_contours_le_above_floor_of_joint
    hδ hω hω₃ hσ hReserve hA hB hJoint hConj
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  intro N M q ell t h
  obtain ⟨he,hq,ht,hh,hB⟩ := hn
  exact ⟨he,hq,ht,hh,hB ell le_rfl hq⟩

end LevyProbe
