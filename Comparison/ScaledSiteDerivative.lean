module

public import Comparison.CenteredSiteTerms
public import Comparison.InterpolationIntegral
public import Comparison.SiteTestDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The samplewise derivative decomposed into actual upper-entry increments. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

private theorem resolventEntryVariation_add {n : ℕ} (x u v : UpperEntries n) (i j : Fin n)
    (E η : ℝ) : resolventEntryVariation x (u + v) i j E η =
      resolventEntryVariation x u i j E η + resolventEntryVariation x v i j E η := by
  simp [resolventEntryVariation, symmetricFill, mul_add, add_mul, Finset.sum_add_distrib, add_comm]

private theorem resolventEntryVariation_smul {n : ℕ} (x v : UpperEntries n) (c : ℝ)
    (i j : Fin n) (E η : ℝ) : resolventEntryVariation x (c • v) i j E η =
      c • resolventEntryVariation x v i j E η := by
  simp only [resolventEntryVariation, symmetricFill, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.real_smul, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem resolventEntryVariation_sum_basis {n : ℕ} (x v : UpperEntries n) (i j : Fin n)
    (E η : ℝ) : resolventEntryVariation x v i j E η =
      ∑ k, v k • resolventEntryVariation x (Pi.single k 1) i j E η := by
  have hsum : v = ∑ k, v k • Pi.single k (1 : ℝ) := by
    ext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  conv_lhs => rw [hsum]
  generalize (Finset.univ : Finset (UpperIndex n)) = S
  induction S using Finset.induction_on with
  | empty => simp [resolventEntryVariation, symmetricFill]
  | insert k S hk ih => simp [Finset.sum_insert hk, resolventEntryVariation_add, resolventEntryVariation_smul, ih]

private theorem addAtSite_zero {n : ℕ} (x : UpperEntries n) (k : UpperIndex n) :
    addAtSite x k 0 = x := by
  ext l
  simp [addAtSite]

private theorem hasDerivAt_addAtSite {n : ℕ} (x : UpperEntries n) (k : UpperIndex n) :
    HasDerivAt (addAtSite x k) (Pi.single k 1) 0 := by
  apply hasDerivAt_pi.2
  intro l
  by_cases h : l = k
  · subst l
    simpa [addAtSite] using (hasDerivAt_id (0 : ℝ)).const_add (x k)
  · simpa [addAtSite, h] using (hasDerivAt_const (0 : ℝ) (x l))

private def projectedVariation {n m : ℕ} (x v : UpperEntries n) (E η : Fin m → ℝ)
    (proj : Fin m → Bool) (i j : Fin m → Fin n) : Fin m → ℝ :=
  fun a => let D := resolventEntryVariation x v (i a) (j a) (E a) (η a)
    if proj a then D.im else D.re

private theorem hasDerivAt_projectedSiteCoordinates_zero {n m : ℕ} (x : UpperEntries n)
    (k : UpperIndex n) (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (hη : ∀ a, 0 < η a) :
    HasDerivAt (projectedSiteCoordinates x k E η proj i j)
      (projectedVariation x (Pi.single k 1) E η proj i j) 0 := by
  apply hasDerivAt_pi.2
  intro a
  have hres := hasDerivAt_resolventEntry_path (hasDerivAt_addAtSite x k) (i a) (j a) (E a) (hη a)
  cases ha : proj a
  · simpa only [projectedSiteCoordinates, projectedVariation, addAtSite_zero, ha,
      Bool.false_eq_true, ite_false, Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hres
  · simpa only [projectedSiteCoordinates, projectedVariation, addAtSite_zero, ha,
      ite_true, Function.comp_def, Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hres

private theorem projectedVariation_eq_sum_basis {n m : ℕ} (x v : UpperEntries n)
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n) :
    projectedVariation x v E η proj i j =
      ∑ k, v k • projectedVariation x (Pi.single k 1) E η proj i j := by
  ext a
  rw [Finset.sum_apply]
  simp only [projectedVariation, resolventEntryVariation_sum_basis x v, Pi.smul_apply]
  cases ha : proj a
  · simpa only [ha, Bool.false_eq_true, ite_false, Complex.reCLM_apply, map_smul] using
      map_sum Complex.reCLM (fun k => v k • resolventEntryVariation x (Pi.single k 1) (i a) (j a) (E a) (η a)) Finset.univ
  · simpa only [ha, ite_true, Complex.imCLM_apply, map_smul] using
      map_sum Complex.imCLM (fun k => v k • resolventEntryVariation x (Pi.single k 1) (i a) (j a) (E a) (η a)) Finset.univ

/-- `psif`: the normalized site velocity removes the common square-root denominator. -/
theorem siteNormalizedVelocity_eq_sqrt_mul_interpolateVelocity {α : ℝ} {n : ℕ}
    (p : Cutoffs α) (law : EntryLaw α) {γ : ℝ} (hγ : γ ∈ Ioo (-1 : ℝ) 1)
    (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n) :
    siteNormalizedVelocity p law γ xw k =
      Real.sqrt (1-γ^2) * interpolateVelocity p law γ xw k := by
  have hsq : 0 < 1-γ^2 := by nlinarith [mul_pos (sub_pos.mpr hγ.2) (show 0 < 1+γ by linarith [hγ.1])]
  have hd := (Real.sqrt_pos.2 hsq).ne'
  unfold siteNormalizedVelocity interpolateVelocity
  field_simp

/-- `psif`, `Proofm1`: the samplewise derivative is the sum of the one-site
test derivatives, multiplied by the site velocities. The factor in front
removes the common interpolation denominator. -/
theorem scaled_interpolationDerivative_eq_sum_siteTestDerivatives {α : ℝ} {n m : ℕ}
    (p : Cutoffs α) (law : EntryLaw α) (E η : Fin m → ℝ) (proj : Fin m → Bool)
    (i j : Fin m → Fin n) (xw : UpperEntries n × UpperEntries n) {γ : ℝ}
    (hγ : γ ∈ Ioo (-1 : ℝ) 1) (hη : ∀ a, 0 < η a)
    (F : (Fin m → ℝ) → ℝ)
    (hF : DifferentiableAt ℝ F (greenCoordinates p law E η proj i j γ xw)) :
    Real.sqrt (1-γ^2) * fderiv ℝ F (greenCoordinates p law E η proj i j γ xw)
      (greenCoordinateVelocities p law E η proj i j γ xw) =
      ∑ k, siteNormalizedVelocity p law γ xw k *
        deriv (F ∘ projectedSiteCoordinates (interpolate p law γ xw) k E η proj i j) 0 := by
  let x := interpolate p law γ xw
  let v := interpolateVelocity p law γ xw
  let L := fderiv ℝ F (greenCoordinates p law E η proj i j γ xw)
  have heval (k : UpperIndex n) : projectedSiteCoordinates x k E η proj i j 0 =
      greenCoordinates p law E η proj i j γ xw := by
    funext a
    simp only [projectedSiteCoordinates, addAtSite_zero, greenCoordinates, x]
  have hterm (k : UpperIndex n) :
      deriv (F ∘ projectedSiteCoordinates x k E η proj i j) 0 =
        L (projectedVariation x (Pi.single k 1) E η proj i j) := by
    have hDiff : DifferentiableAt ℝ F (projectedSiteCoordinates x k E η proj i j 0) := heval k ▸ hF
    have h := (hDiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_projectedSiteCoordinates_zero x k E η proj i j hη)).deriv
    simpa only [heval k, L] using h
  change Real.sqrt (1-γ^2) * L (projectedVariation x v E η proj i j) = _
  rw [projectedVariation_eq_sum_basis, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hterm, siteNormalizedVelocity_eq_sqrt_mul_interpolateVelocity p law hγ, map_smul, smul_eq_mul, mul_assoc]

/-- `gammalambda`: stepping from the removed start by Γ gives exactly the
interpolated site, including the Gaussian share. -/
theorem addAtSite_removedSiteStart_siteGamma {α : ℝ} {n : ℕ} (p : Cutoffs α)
    (law : EntryLaw α) (γ : ℝ) (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n) :
    addAtSite (removedSiteStart p law γ xw k) k (siteGamma p law γ xw k) =
      interpolate p law γ xw := by
  rw [removedSiteStart_eq_addAtSite]
  funext l
  by_cases hl : l = k <;> simp [addAtSite, hl]

/-- `Proofm1`: the site derivative of the analytic test uses the same Taylor
path based at the removed matrix, evaluated at its actual Γ increment. -/
theorem deriv_siteTest_interpolate_eq_removed {α : ℝ} {n m : ℕ}
    (p : Cutoffs α) (law : EntryLaw α) (E η : Fin m → ℝ) (proj : Fin m → Bool)
    (i j : Fin m → Fin n) (xw : UpperEntries n × UpperEntries n) (γ : ℝ) (k : UpperIndex n)
    (hη : ∀ a, η a ≠ 0) {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) :
    deriv (F ∘ projectedSiteCoordinates (interpolate p law γ xw) k E η proj i j) 0 =
      deriv (F ∘ projectedSiteCoordinates (removedSiteStart p law γ xw k) k E η proj i j)
        (siteGamma p law γ xw k) := by
  let x := interpolate p law γ xw
  let D := removedSiteStart p law γ xw k
  let g := siteGamma p law γ xw k
  let f := F ∘ projectedSiteCoordinates D k E η proj i j
  have hx : addAtSite D k g = x := addAtSite_removedSiteStart_siteGamma p law γ xw k
  have harg (t : ℝ) : addAtSite x k t = addAtSite D k (t+g) := by
    rw [← hx]
    funext l
    by_cases hl : l = k
    · simp [addAtSite, hl]
      ring
    · simp [addAtSite, hl]
  have heq : F ∘ projectedSiteCoordinates x k E η proj i j = f ∘ (fun t : ℝ => t+g) := by
    funext t
    have hcoords : projectedSiteCoordinates x k E η proj i j t =
        projectedSiteCoordinates D k E η proj i j (t+g) := by
      funext a
      simp only [projectedSiteCoordinates, harg]
    exact congrArg F hcoords
  have hd : DifferentiableAt ℝ f g :=
    (hF.differentiable (by simp)).differentiableAt.comp g
      ((contDiff_projectedSiteCoordinates D k E η proj i j hη).differentiable (by simp)).differentiableAt
  have hinner : HasDerivAt (fun t : ℝ => t+g) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const g
  have houter : HasDerivAt f (deriv f g) ((fun t : ℝ => t+g) 0) := by
    simpa only [zero_add] using hd.hasDerivAt
  have hshift := houter.comp (0 : ℝ) hinner
  change deriv (F ∘ projectedSiteCoordinates x k E η proj i j) 0 = deriv f g
  rw [heq]
  simpa only [mul_one] using hshift.deriv

/-- `psif`, `Proofm1`: the scaled derivative of the conditioned observable
is the integral of its exact upper-site expansion along the removed paths. -/
theorem scaled_deriv_conditionalGreenObservable_eq_integral_sum_sites {α : ℝ} {n m : ℕ}
    (hn : 0 < n) (p : Cutoffs α) (law : EntryLaw α) (label : UpperIndex n → Bool)
    (hpos : 0 < jointWithGOE law n (labelClass p label)) (E η : Fin m → ℝ)
    (proj : Fin m → Bool) (i j : Fin m → Fin n) {γ : ℝ} (hγ : γ ∈ Ioo (-1 : ℝ) 1)
    (hη : ∀ a, 0 < η a) {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) :
    Real.sqrt (1-γ^2) * deriv (fun t => ∫ xw,
      F (greenCoordinates p law E η proj i j t xw) ∂(conditionalLabelLaw p law label)) γ =
      ∫ xw, ∑ k, siteNormalizedVelocity p law γ xw k *
        deriv (F ∘ projectedSiteCoordinates (removedSiteStart p law γ xw k) k E η proj i j)
          (siteGamma p law γ xw k) ∂(conditionalLabelLaw p law label) := by
  rw [(hasDerivAt_conditionalGreenObservable hn p law label hpos E η proj i j hη hF hγ).deriv,
    ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun xw => by
    simp_rw [← fderiv_apply_eq_sum_coordinateDerivative,
      scaled_interpolationDerivative_eq_sum_siteTestDerivatives p law E η proj i j xw hγ hη F
        ((hF.differentiable (by simp)).differentiableAt),
      deriv_siteTest_interpolate_eq_removed p law E η proj i j xw γ _ (fun a => (hη a).ne') hF]

end LevyProbe
