module

public import Gaussian.FiniteInversePoleCube
public import Gaussian.FreeCauchyPrimitive

/-! Differentiation along the real external axis with positive internal height. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem hasDerivAt_freeBranchPoint_real {s : ℝ} (v : ι → ℝ) (hs : 0 < s)
    (E : ℝ) (hHeight : 0 < (freeBranchPoint v hs (E : ℂ)).im)
    (hStab : 1-(s : ℂ)*inversePoleProductAverage v (freeBranchPoint v hs (E : ℂ))
      (freeBranchPoint v hs (E : ℂ)) ≠ 0) :
    let w := fun e : ℝ => freeBranchPoint v hs (e : ℂ)
    HasDerivAt w (1-(s : ℂ)*inversePoleProductAverage v (w E) (w E))⁻¹ E := by
  intro w
  let k := fun e => inversePoleProductAverage v (w e) (w E)
  let d := fun e => (1 : ℂ)-(s : ℂ)*k e
  have hW : Continuous w := (continuous_freeBranchPoint v hs).comp Complex.continuous_ofReal
  have hK : ContinuousAt k E := by
    have hI : ContinuousAt (fun q => inversePoleProductAverage v q (w E)) (w E) :=
      continuousAt_inversePoleProductAverage_left v hHeight (w E)
    exact hI.tendsto.comp (hW.continuousAt (x := E)).tendsto
  have hD : ContinuousAt d E := continuousAt_const.sub (continuousAt_const.mul hK)
  have hLimit : Tendsto (fun e => (d e)⁻¹) (𝓝[≠] E) (𝓝 ((d E)⁻¹)) :=
    (hD.inv₀ hStab).mono_left nhdsWithin_le_nhds
  have hNear : ∀ᶠ e in 𝓝[≠] E, 0 < (w e).im :=
    ((Complex.continuous_im.comp hW).continuousAt.eventually (lt_mem_nhds hHeight)).filter_mono
      nhdsWithin_le_nhds
  have hNE : ∀ᶠ e in 𝓝[≠] E, d e ≠ 0 :=
    (hD.eventually_ne hStab).filter_mono nhdsWithin_le_nhds
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply hLimit.congr'
  filter_upwards [hNear,hNE,self_mem_nhdsWithin (s := ({E} : Set ℝ)ᶜ) (a := E)] with e he hd heE
  have hD₀ : ((e-E : ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (show e ≠ E from heE))
  have hChar (x : ℝ) : w x-(s : ℂ)*stieltjesVector v (w x) = (x : ℂ) :=
    characteristic_freeBranchPoint v hs (by rw [Complex.ofReal_im])
  have hSt := stieltjesVector_sub_eq_mul_inversePoleProductAverage v he hHeight
  have hEq : (w e-w E)*d e = ((e-E : ℝ):ℂ) := by
    unfold d k
    push_cast
    linear_combination hChar e-hChar E+(s : ℂ)*hSt
  symm
  rw [← one_div]
  apply (eq_div_iff hd).mpr
  simp only [slope_def_module,RCLike.real_smul_eq_coe_mul,RCLike.ofReal_inv]
  rw [mul_assoc,hEq]
  exact inv_mul_cancel₀ hD₀

omit [Nonempty ι] in
theorem hasDerivAt_stieltjesVector_complex (v : ι → ℝ) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (stieltjesVector v) (inversePoleProductAverage v w w) w := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    hasDerivAt_inversePole_complex v i hw).const_mul (Fintype.card ι : ℂ)⁻¹
  have he : (fun y : ℂ => (Fintype.card ι : ℂ)⁻¹*∑ i, inversePole v y i) =
      stieltjesVector v := by
    funext y
    rfl
  rw [he] at h
  simpa only [inversePoleProductAverage,pow_two] using h

theorem hasDerivAt_freeBranchStieltjes_real {s : ℝ} (v : ι → ℝ) (hs : 0 < s)
    (E : ℝ) (hHeight : 0 < (freeBranchPoint v hs (E : ℂ)).im)
    (hStab : 1-(s : ℂ)*inversePoleProductAverage v (freeBranchPoint v hs (E : ℂ))
      (freeBranchPoint v hs (E : ℂ)) ≠ 0) :
    let w := fun e : ℝ => freeBranchPoint v hs (e : ℂ)
    let K := inversePoleProductAverage v (w E) (w E)
    HasDerivAt (fun e => stieltjesVector v (w e)) (K/(1-(s : ℂ)*K)) E := by
  intro w K
  have h := (hasDerivAt_stieltjesVector_complex v hHeight).comp E
    (hasDerivAt_freeBranchPoint_real v hs E hHeight hStab)
  simpa only [Function.comp_def,div_eq_mul_inv] using h

end LevyProbe
