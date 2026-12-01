module

public import Gaussian.DeformedShiftKernelWardBounds
public import Gaussian.DeformedShiftExpectedDenominatorAverage
public import Gaussian.DeformedShiftNativeStability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The characteristic derivative keeps horizontal distances in both
same-sign and mixed-sign variance contours, as in (6.168).
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators ComplexConjugate

namespace LevyProbe

/-- The derivative of the spectral characteristic point is the resolvent
stability response. -/
theorem hasDerivAt_deformedShiftSubordinatePoint
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (deformedShiftSubordinatePoint u t)
      (1+(t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z) z :=
  (hasDerivAt_id z).fun_add
    ((differentiableAt_deformedFreeStieltjesComplex hn u ht hz).hasDerivAt.const_mul (t : ℂ))

/-- A lower real stability margin passes to the reciprocal derivative.
The actual finite Ward mass bounds the stability denominator above by two. -/
theorem re_deriv_deformedShiftSubordinatePoint_ge
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z.im ≠ 0) {b : ℝ} (hb : 0 ≤ b)
    (hRe : b ≤ (1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z).re) :
    b/4 ≤ (deriv (deformedShiftSubordinatePoint u t) z).re := by
  let S := 1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z
  have hS := deformedShiftSubordination_stability_mul_response hn u ht hz
  have hInv : 1+(t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z = S⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [S,mul_comm] using hS)
  have hS₀ : S ≠ 0 := by
    intro h
    change S*(1+(t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z) = 1 at hS
    rw [h,zero_mul] at hS
    exact zero_ne_one hS
  have hMass : ‖(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z‖ ≤ 1 := by
    unfold deformedShiftSubordinatePoleSquareMean
    rw [norm_mul,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ht.le).trans ?_
    simp only [norm_pow]
    rw [← mul_assoc,← div_eq_mul_inv]
    exact (deformedShiftSubordinatePole_ward_lt_one hn u ht hz).le
  have hNorm : ‖S‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hMass])
  have hSq : Complex.normSq S ≤ 4 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans_eq (by norm_num)
  rw [(hasDerivAt_deformedShiftSubordinatePoint hn u ht hz).deriv,hInv,Complex.inv_re]
  apply (le_div_iff₀ (Complex.normSq_pos.mpr hS₀)).2
  exact (mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ b/4)).trans_eq (by ring) |>.trans hRe

/-- The lower-real stability margin from the native bulk corridor
controls the derivative of the physical characteristic at either sign. -/
theorem eventually_deformedShift_native_subordinate_re_derivative_ge
    {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let H := 1/(16*A^2)
    let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
      RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r →
      (∀ j k, j ≠ k → symmetricFill u j k = 0) →
      0 < t ∧ ∀ z : ℂ, z.re ∈ Icc (E₀-r/2) (E₀+r/2) → 0 < |z.im| → |z.im| ≤ H →
        b/4 ≤ (deriv (deformedShiftSubordinatePoint u t) z).re := by
  intro H b
  obtain ⟨n₀,hCorr⟩ := eventually_diagonalCharacteristic_regular_corridor hδ hA
  refine ⟨n₀,?_⟩
  intro n hn hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₁ ht₂ hu
  obtain ⟨ht,_,hCorr⟩ := hCorr n hn hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₁ ht₂ hu
  refine ⟨ht,?_⟩
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hb : 0 ≤ b := by dsimp only [b]; exact le_min zero_le_one (by positivity)
  let d := fun j => symmetricFill u j j
  let S (z : ℂ) := 1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z
  have hUpper (z : ℂ) (hE : z.re ∈ Icc (E₀-r/2) (E₀+r/2)) (hz : 0 < z.im) (hH : z.im ≤ H) :
      b ≤ (S z).re := by
    let w := deformedShiftSubordinatePoint u t z
    have hw : w = subordinatePoint u t z.re z.im := by
      simp only [w,subordinatePoint,deformedShiftSubordinatePoint,
        deformedFreeStieltjesComplex_of_im_nonneg u t hz.le,Complex.re_add_im]
    have hR (j : Fin n) : (z-(symmetricFill u j j : ℂ)+(t : ℂ)*deformedFreeStieltjesComplex u t z)⁻¹ =
        -inversePole d w j := by
      rw [show z-(symmetricFill u j j : ℂ)+(t : ℂ)*deformedFreeStieltjesComplex u t z =
          -((d j : ℂ)-w) by unfold d w deformedShiftSubordinatePoint; ring,inv_neg]
      rfl
    have he : characteristicSlope d t w = S z := by
      unfold characteristicSlope S
      rw [Fintype.card_fin,Complex.ofReal_div,Complex.ofReal_natCast,
        deformedShiftSubordinatePoleSquareMean_eq_reference hn₀ u hu ht.le hz.ne']
      simp_rw [hR,even_two.neg_pow]
      ring
    rw [←he,hw]
    exact (hCorr z.re z.im ⟨hE,hz,hz.le,hH⟩).2.2.2
  have hReflect (z : ℂ) (hZ : z.im ≠ 0) : S (conj z) = conj (S z) := by
    have hG (j : Fin n) :
        deformedShiftSubordinatePole u t (conj z) j = conj (deformedShiftSubordinatePole u t z j) := by
      simp only [deformedShiftSubordinatePole,deformedShiftSubordinatePoint_conj u t hZ,inversePole,
        map_inv₀,map_sub,Complex.conj_ofReal]
    simp only [S,deformedShiftSubordinatePoleSquareMean,hG,map_sub,map_mul,map_one,map_inv₀,map_natCast,
      map_sum,map_pow,Complex.conj_ofReal]
  intro z hE hz hH
  refine re_deriv_deformedShiftSubordinatePoint_ge hn₀ u ht (abs_pos.mp hz) hb ?_
  change b ≤ (S z).re
  rcases lt_or_gt_of_ne (abs_pos.mp hz) with h | h
  · have h' : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using h
    have he := hUpper (conj z) (by simpa only [Complex.conj_re] using hE) h'
      (by simpa only [Complex.conj_im,abs_of_neg h] using hH)
    simpa only [hReflect z h.ne,Complex.conj_re] using he
  · exact hUpper z hE h (by simpa only [abs_of_pos h] using hH)

/-- The common-height positive horizontal separation persists if either
spectral argument is reflected. The real part is unchanged by reflection. -/
theorem scaled_abs_sub_le_norm_deformedShiftSubordinatePoint_same_abs_height
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {l r e x y : ℝ} (he : 0 < e) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    {c : ℝ} (hc : 0 ≤ c)
    (hSlope : ∀ s ∈ Icc l r, c ≤
      (deriv (deformedShiftSubordinatePoint u t) ((s : ℂ)+(e : ℂ)*Complex.I)).re)
    {η ξ : ℝ} (hη : |η| = e) (hξ : |ξ| = e) :
    c*|x-y| ≤ ‖deformedShiftSubordinatePoint u t ((x : ℂ)+(η : ℂ)*Complex.I) -
      deformedShiftSubordinatePoint u t ((y : ℂ)+(ξ : ℂ)*Complex.I)‖ := by
  let ζ := deformedShiftSubordinatePoint u t
  let z (s : ℝ) := (s : ℂ)+(e : ℂ)*Complex.I
  let f (s : ℝ) := (ζ (z s)).re
  let F (s : ℝ) := f s-c*s
  have hz (s : ℝ) : (z s).im = e := by simp [z,Complex.mul_im]
  have hd (s : ℝ) : HasDerivAt f (deriv ζ (z s)).re s := by
    have hZ : HasDerivAt z 1 s := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).add_const _
    have hζ := hasDerivAt_deformedShiftSubordinatePoint hn u ht (show (z s).im ≠ 0 by rw [hz]; exact he.ne')
    have h := hζ.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s hZ
    have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
    change HasDerivAt f (deriv (deformedShiftSubordinatePoint u t) (z s)).re s
    rw [hζ.deriv]
    simpa only [f,ζ,z,Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,one_mul,Complex.reCLM_apply] using h'
  have hF (s : ℝ) : HasDerivAt F ((deriv ζ (z s)).re-c) s := by
    simpa only [F,mul_one,id_eq] using (hd s).fun_sub ((hasDerivAt_id s).const_mul c)
  have hMono : MonotoneOn F (Icc l r) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.2 fun s => (hF s).continuousAt).continuousOn
      (fun s _ => (hF s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hF s).deriv]; exact sub_nonneg.mpr (hSlope s (interior_subset hs)))
  have hReflect (s a : ℝ) (ha : |a| = e) :
      (ζ ((s : ℂ)+(a : ℂ)*Complex.I)).re=f s := by
    rcases le_or_gt 0 a with h | h
    · simpa only [f,z,abs_of_nonneg h] using congrArg (fun b : ℝ => (ζ ((s : ℂ)+(b : ℂ)*Complex.I)).re) ha
    · have ha' : a = -e := by
        rw [abs_of_neg h] at ha
        linarith only [ha]
      rw [ha']
      have hEq : (s : ℂ)+((-e : ℝ):ℂ)*Complex.I = conj (z s) := by
        simp only [z,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
        ring
      rw [hEq]
      simpa only [ζ,Complex.conj_re] using congrArg Complex.re
        (deformedShiftSubordinatePoint_conj u t (show (z s).im ≠ 0 by rw [hz]; exact he.ne'))
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re,hReflect x η hη,hReflect y ξ hξ]
  rcases le_total x y with h | h
  · have hh := hMono hx hy h
    change f x-c*x ≤ f y-c*y at hh
    have hxy : f x-f y ≤ 0 := by linarith only [hh,mul_nonneg hc (sub_nonneg.mpr h)]
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos hxy]
    linarith only [hh]
  · have hh := hMono hy hx h
    change f y-c*y ≤ f x-c*x at hh
    have hxy : 0 ≤ f x-f y := by linarith only [hh,mul_nonneg hc (sub_nonneg.mpr h)]
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg hxy]
    linarith only [hh]

end LevyProbe
