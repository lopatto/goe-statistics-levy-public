module

public import Gaussian.DeformedShiftVarianceContourNativeCorridor
public import Gaussian.DeformedShiftVarianceContourSameHeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The native initial regularity alone controls all four horizontal
variance contours, including their near mixed-sign pole. -/

@[expose] public section
noncomputable section

open Filter Set

namespace LevyProbe

theorem eventually_deformedShiftVarianceContour_native_horizontal
    {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let H := 1/(16*A^2)
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
      0 < r → r ≤ 1 → (n:ℝ)^(δ-1) ≤ η₀ → (n:ℝ)^(2*δ)*η₀ < r →
      RegularAt u E₀ r η₀ 1 A → (n:ℝ)^δ*η₀ ≤ t → t ≤ (n:ℝ)^(-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      0 < t ∧ ∀ {x y ε η ζ : ℝ}, x ∈ Icc (E₀-r/2) (E₀+r/2) → y ∈ Icc (E₀-r/2) (E₀+r/2) →
        0 < ε → ε ≤ H → |η| = ε → |ζ| = ε →
        let z := (x:ℂ)+(η:ℂ)*Complex.I
        let w := (y:ℂ)+(ζ:ℂ)*Complex.I
        let P := deformedShiftVarianceContourWeightedPrimitive u t z w
        (η=ζ → ‖P‖ ≤ C/t) ∧ (η≠ζ → ‖P+(z-w)⁻¹‖ ≤ C/t) ∧
          (t ≤ |x-y| → ‖P‖ ≤ C*Real.sqrt t/(|x-y| *Real.sqrt |x-y|)) := by
  intro H
  let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
  let c := b/4
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hb : 0 < b := lt_min zero_lt_one (by positivity)
  have hc : 0 < c := by unfold c; positivity
  have hc₁ : c ≤ 1 := by
    have hb₁ : b ≤ 1 := min_le_left _ _
    unfold c
    linarith only [hb₁]
  let L := b⁻¹+1
  let C := L*A/b + b⁻¹*A+A/b + 6*L*Real.sqrt A/(c*Real.sqrt c)
  have hL : 0 < L := by unfold L; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  obtain ⟨nStable,hStable⟩ := eventually_deformedShift_native_stability hδ hA
  obtain ⟨nSlope,hSlope⟩ := eventually_deformedShift_native_subordinate_re_derivative_ge hδ hA
  obtain ⟨nCorr,hCorr⟩ := eventually_deformedShift_native_subordinate_corridor hδ hA
  have hLarge : Tendsto (fun n : ℕ => (n:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨nLarge,hLarge⟩ := eventually_atTop.mp (hLarge.eventually_ge_atTop c⁻¹)
  refine ⟨max (max nStable nSlope) (max nCorr nLarge),?_⟩
  intro n hn hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₀ ht₁ hu
  have hEarly := (le_max_left (max nStable nSlope) (max nCorr nLarge)).trans hn
  have hLate := (le_max_right (max nStable nSlope) (max nCorr nLarge)).trans hn
  obtain ⟨ht,hStable⟩ := hStable n ((le_max_left _ _).trans hEarly) hn₀ u E₀ r η₀ t
    hr hr₁ hη₀ hScale hReg ht₀ ht₁ hu
  obtain ⟨_,hSlope⟩ := hSlope n ((le_max_right _ _).trans hEarly) hn₀ u E₀ r η₀ t
    hr hr₁ hη₀ hScale hReg ht₀ ht₁ hu
  obtain ⟨_,hCorr⟩ := hCorr n ((le_max_left _ _).trans hLate) hn₀ u E₀ r η₀ t
    hr hr₁ hη₀ hScale hReg ht₀ ht₁ hu
  have hη₀pos : 0 < η₀ := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₀) _).trans_le hη₀
  refine ⟨ht,?_⟩
  intro x y ε η ζ hx hy hε hH hη hζ z w P
  have hZi : z.im = η := by simp [z,Complex.mul_im]
  have hWi : w.im = ζ := by simp [w,Complex.mul_im]
  have hz : z.im ≠ 0 := by rw [hZi]; exact abs_pos.mp (hη.symm ▸ hε)
  have hw : w.im ≠ 0 := by rw [hWi]; exact abs_pos.mp (hζ.symm ▸ hε)
  have hZ := hStable z (by simpa [z,Complex.mul_re] using hx)
    (by rw [hZi,hη]; exact hε) (by rwa [hZi,hη])
  have hP (j : Fin n) : ‖deformedShiftSubordinatePole u t z j‖ ≤ A/t := by
    have h := (inv_le_inv₀ (add_pos_of_nonneg_of_pos (abs_nonneg z.im) (div_pos ht hA₀))
      (div_pos ht hA₀)).mpr (le_add_of_nonneg_left (abs_nonneg z.im))
    simpa only [inv_div] using (hZ.2.2 j).trans h
  have hNonneg1 : 0 ≤ L*A/b := by positivity
  have hNonneg2 : 0 ≤ b⁻¹*A+A/b := by positivity
  have hNonneg3 : 0 ≤ 6*L*Real.sqrt A/(c*Real.sqrt c) := by positivity
  have hBound1 : L*A/b ≤ C := by unfold C; linarith only [hNonneg2,hNonneg3]
  have hBound2 : b⁻¹*A+A/b ≤ C := by unfold C; linarith only [hNonneg1,hNonneg3]
  have hBound3 : 6*L*Real.sqrt A/(c*Real.sqrt c) ≤ C := by
    unfold C
    linarith only [hNonneg1,hNonneg2]
  refine ⟨?_,?_,?_⟩
  · intro he
    have hDs : ‖deformedShiftFreeDividedDifference u t z w‖ ≤ L/t := by
      change ‖deformedShiftFreeDividedDifference u t ((x:ℂ)+(η:ℂ)*Complex.I)
        ((y:ℂ)+(ζ:ℂ)*Complex.I)‖ ≤ _
      rw [← he]
      refine norm_deformedShiftFreeDividedDifference_same_height_le hn₀ u ht
        (by rwa [hZi] at hz) hx hy (fun v hv => ?_)
      let v' := (v:ℂ)+(η:ℂ)*Complex.I
      have hv' : v'.im = η := by simp [v',Complex.mul_im]
      have hD := (hStable v' (by simpa [v',Complex.mul_re] using hv)
        (by rw [hv',hη]; exact hε) (by rwa [hv',hη])).2.1
      exact norm_deriv_deformedFreeStieltjesComplex_le_of_response u ht hD
    exact (norm_deformedShiftVarianceContourWeightedPrimitive_near_same_le hn₀ u ht hz hw
      hb hA₀.le hZ.1 hP hDs).trans (div_le_div_of_nonneg_right hBound1 ht.le)
  · intro he
    let Z := deformedShiftSubordinatePoint u t z
    let W := deformedShiftSubordinatePoint u t w
    have hCz := hCorr z (by simpa [z,Complex.mul_re] using hx)
      (by rw [hZi,hη]; exact hε) (by rwa [hZi,hη])
    have hCw := hCorr w (by simpa [w,Complex.mul_re] using hy)
      (by rw [hWi,hζ]; exact hε) (by rwa [hWi,hζ])
    have hZW : t/A ≤ ‖Z-W‖ := by
      have hOpp : η = -ζ := by
        rcases abs_eq_abs.mp (hη.trans hζ.symm) with h | h
        · exact (he h).elim
        · exact h
      have hLowerZ : t/A ≤ |Z.im| := (le_add_of_nonneg_left (abs_nonneg _)).trans hCz.2.2.1
      have hLowerW : t/A ≤ |W.im| := (le_add_of_nonneg_left (abs_nonneg _)).trans hCw.2.2.1
      apply le_trans _ (Complex.abs_im_le_norm _)
      rw [Complex.sub_im]
      by_cases hp : 0 < η
      · have hZP : 0 < Z.im := hCz.2.1.mpr (hZi.symm ▸ hp)
        have hWN : W.im ≤ 0 := not_lt.mp (fun h => by
          have hh := hCw.2.1.mp h
          rw [hWi,show ζ = -η by linarith only [hOpp]] at hh
          linarith)
        rw [abs_of_pos hZP] at hLowerZ
        exact hLowerZ.trans ((by linarith only [hWN] : Z.im ≤ Z.im-W.im).trans (le_abs_self _))
      · have hZP : Z.im ≤ 0 := not_lt.mp (fun h => hp (hZi ▸ hCz.2.1.mp h))
        have hηN : η < 0 := lt_of_le_of_ne (not_lt.mp hp) (by rwa [hZi] at hz)
        have hWP : 0 < W.im := hCw.2.1.mpr (by rw [hWi,show ζ = -η by linarith only [hOpp]]; linarith)
        rw [abs_of_pos hWP] at hLowerW
        exact hLowerW.trans ((by linarith only [hZP] : W.im ≤ -(Z.im-W.im)).trans (neg_le_abs _))
    have hzw : z ≠ w := fun h => he (by simpa only [hZi,hWi] using congrArg Complex.im h)
    have h := norm_deformedShiftVarianceContourWeightedPrimitive_add_physicalPole_le hn₀ u ht hz hw hzw
      hb (inv_pos.mpr hA₀) hA₀.le (by simpa only [div_eq_mul_inv,mul_comm] using hZW) hZ.1 hP hZ.2.1
    rw [div_inv_eq_mul] at h
    exact h.trans (div_le_div_of_nonneg_right hBound2 ht.le)
  · intro hd
    have hd₀ : 0 < |x-y| := ht.trans_le hd
    let k := c*|x-y|
    have hk : 0 < k := mul_pos hc hd₀
    have hk₁ : k ≤ 1 := by
      have hXY : |x-y| ≤ r := abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩
      exact (mul_le_of_le_one_left hd₀.le hc₁).trans (hXY.trans hr₁)
    have hk₀ : η₀ ≤ k := by
      have hOne : 1 ≤ c*(n:ℝ)^δ := by
        have h := mul_le_mul_of_nonneg_left (hLarge n ((le_max_right _ _).trans hLate)) hc.le
        rwa [mul_inv_cancel₀ hc.ne'] at h
      calc
        _ ≤ (c*(n:ℝ)^δ)*η₀ := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hOne hη₀pos.le
        _ ≤ c*t := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht₀ hc.le
        _ ≤ k := mul_le_mul_of_nonneg_left hd hc.le
    have hPhy : k ≤ ‖z-w‖ := (mul_le_of_le_one_left hd₀.le hc₁).trans
      (by simpa [z,w,Complex.mul_re] using Complex.abs_re_le_norm (z-w))
    have hSep : k ≤ ‖deformedShiftSubordinatePoint u t z-deformedShiftSubordinatePoint u t w‖ :=
      scaled_abs_sub_le_norm_deformedShiftSubordinatePoint_same_abs_height hn₀ u ht hε hx hy hc.le
        (fun s hs => hSlope ((s:ℂ)+(ε:ℂ)*Complex.I)
          (by simpa [Complex.mul_re] using hs) (by simpa [Complex.mul_im,abs_of_pos hε] using hε)
          (by simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
            Complex.I_im,mul_one,zero_mul,add_zero,zero_add,abs_of_pos hε] using hH)) hη hζ
    have hRe (v : ℂ) (hv : v.re ∈ Icc (E₀-r/2) (E₀+r/2)) (hIm : |v.im| = ε) :
        (deformedShiftSubordinatePoint u t v).re ∈ Icc (E₀-r) (E₀+r) :=
      (hCorr v hv (hIm.symm ▸ hε) (hIm.symm ▸ hH)).1
    have hRawZ := stieltjesVector_raised_im_le_of_regularAt u hReg
      (hRe z (by simpa [z,Complex.mul_re] using hx) (hZi.symm ▸ hη)) hk hk₀ hk₁
    have hRawW := stieltjesVector_raised_im_le_of_regularAt u hReg
      (hRe w (by simpa [w,Complex.mul_re] using hy) (hWi.symm ▸ hζ)) hk hk₀ hk₁
    have h : ‖P‖ ≤ 6*L*Real.sqrt (A*t)/(k*Real.sqrt k) :=
      norm_deformedShiftVarianceContourWeightedPrimitive_separated_le hn₀ u ht hk hz hw
        hPhy hSep hRawZ hRawW hZ.2.1
    refine h.trans (le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBound3 (Real.sqrt_nonneg _)) (by positivity)))
    apply le_of_eq
    unfold k
    rw [Real.sqrt_mul hA₀.le,Real.sqrt_mul hc.le]
    field_simp [hc.ne',(Real.sqrt_pos.mpr hc).ne',hd₀.ne',(Real.sqrt_pos.mpr hd₀).ne']

end LevyProbe
