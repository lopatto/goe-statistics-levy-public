module

public import Gaussian.GOEShiftArcsineDerivative
public import Gaussian.GOEShiftArcsineInfinity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The exact semicircle equation with the manuscript's Stieltjes convention. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace LevyProbe

/-- The arcsine transform is the solution of the squared inverse-slope
identity normalized at infinity. -/
theorem goeArcsineStieltjes_quadratic_of_pos (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (((E : ℂ) + (η : ℂ) * Complex.I)^2 - 4) * goeArcsineStieltjes E η ^ 2 = 1 := by
  let z (s : ℝ) : ℂ := (E : ℂ) + (s : ℂ) * Complex.I
  let A := goeArcsineStieltjes E
  let J (s : ℝ) : ℂ := (z s^2 - 4) * A s^2
  have hZ (s : ℝ) : HasDerivAt z Complex.I s := by
    have hCast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
      change HasDerivAt Complex.ofRealCLM (Complex.ofRealCLM (1 : ℝ)) s
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
    simpa only [z, zero_add, one_mul] using
      HasDerivAt.fun_add (hasDerivAt_const s (E : ℂ)) (hCast.mul_const Complex.I)
  have hJ (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : HasDerivAt J 0 s := by
    let Q := ∫ x, Complex.ofReal (goeArcsineDensity x) * helfferScalarResolvent x E s ^ 2
    have hA : HasDerivAt A (Complex.I * Q) s := hasDerivAt_goeArcsineStieltjes_height E hs
    have hZ₂ : HasDerivAt (fun t => z t^2 - 4) (2 * z s * Complex.I) s := by
      simpa using ((hZ s).pow 2).sub_const (4 : ℂ)
    have hA₂ : HasDerivAt (fun t => A t^2) (2 * A s * (Complex.I * Q)) s := by
      change HasDerivAt (A^2) (2 * A s * (Complex.I * Q)) s
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hA.pow 2
    refine (hZ₂.fun_mul hA₂).congr_deriv ?_
    have hPositive : 0 < s := hs
    have hRel : z s * A s + (z s^2 - 4) * Q = 0 :=
      goeArcsineStieltjes_pole_sq_relation E hPositive.ne'
    linear_combination (2 * Complex.I * A s) * hRel
  have hConst (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : J s = J η :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (hJ t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hJ t ht).deriv) hs hη
  have hAtTop : Tendsto J atTop (𝓝 (J η)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (hConst s hs).symm
  have hLim : Tendsto J atTop (𝓝 1) := by
    have hA : Tendsto A atTop (𝓝 0) := tendsto_goeArcsineStieltjes_atTop E
    have hZA : Tendsto (fun s => z s * A s) atTop (𝓝 (-1)) := tendsto_mul_goeArcsineStieltjes_atTop E
    have hL : Tendsto (fun s => (z s * A s)^2 - 4 * A s^2) atTop (𝓝 1) := by
      simpa using (hZA.pow 2).sub ((hA.pow 2).const_mul (4 : ℂ))
    exact hL.congr (fun s => by dsimp only [J]; ring)
  exact tendsto_nhds_unique hAtTop hLim

private theorem goeSemicircleStieltjes_quadratic_of_pos (E : ℝ) {η : ℝ} (hη : 0 < η) :
    1 + ((E : ℂ) + (η : ℂ) * Complex.I) * goeSemicircleStieltjes E η +
      goeSemicircleStieltjes E η ^ 2 = 0 := by
  let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  let m := goeSemicircleStieltjes E η
  let A := goeArcsineStieltjes E η
  have hA : (z^2-4)*A^2 = 1 := goeArcsineStieltjes_quadratic_of_pos E hη
  have hM : 2*m+z = (4-z^2)*A := goeArcsineStieltjes_mul_four_sub_sq E hη.ne'
  have hB : (2*m+z)^2 = z^2-4 := by
    rw [hM]
    calc
      _ = (z^2-4)*((z^2-4)*A^2) := by ring
      _ = _ := by rw [hA, mul_one]
  change 1+z*m+m^2 = 0
  linear_combination (1/4 : ℂ) * hB

theorem goeSemicircleStieltjes_neg_height (E η : ℝ) :
    goeSemicircleStieltjes E (-η) = conj (goeSemicircleStieltjes E η) := by
  unfold goeSemicircleStieltjes
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [helfferScalarResolvent, map_mul, map_sub, map_inv₀, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg]
  congr 2 <;> ring

/-- The actual semicircle Stieltjes integral solves the semicircle quadratic
equation at every nonreal spectral parameter. -/
theorem goeSemicircleStieltjes_quadratic (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    1 + ((E : ℂ) + (η : ℂ) * Complex.I) * goeSemicircleStieltjes E η +
      goeSemicircleStieltjes E η ^ 2 = 0 := by
  by_cases hη₀ : 0 < η
  · exact goeSemicircleStieltjes_quadratic_of_pos E hη₀
  have hη₁ : 0 < -η := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hη₀) hη)
  have hC := congrArg (starRingEnd ℂ) (goeSemicircleStieltjes_quadratic_of_pos E hη₁)
  have hM : conj (goeSemicircleStieltjes E (-η)) = goeSemicircleStieltjes E η := by
    rw [goeSemicircleStieltjes_neg_height, Complex.conj_conj]
  simpa only [map_add, map_mul, map_pow, map_zero, map_one, Complex.ofReal_neg,
    map_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, neg_neg, hM] using hC

/-- The loop stability coefficient is nonzero at every nonreal spectral parameter. -/
theorem goeSemicircleStieltjes_slope_ne_zero (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ((E : ℂ) + (η : ℂ) * Complex.I) + 2 * goeSemicircleStieltjes E η ≠ 0 := by
  let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  let m := goeSemicircleStieltjes E η
  have hQ : 1 + z*m+m^2 = 0 := goeSemicircleStieltjes_quadratic E hη
  have hEq : (z+2*m)^2 = (z-2)*(z+2) := by linear_combination 4*hQ
  have hz (a : ℝ) : z - (a : ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [z, Complex.mul_im, hη] at hi
  have h₁ : z - 2 ≠ 0 := by simpa using hz 2
  have h₂ : z + 2 ≠ 0 := by simpa using hz (-2)
  change z+2*m ≠ 0
  intro h
  apply (mul_ne_zero h₁ h₂)
  rw [← hEq, h, zero_pow (by norm_num : 2 ≠ 0)]

end LevyProbe
