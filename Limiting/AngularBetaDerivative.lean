module

public import Limiting.AngularBetaOperator
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Differentiating the compensated beta operator gives a Markov averaging operator. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Real Topology

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- The beta transition acting on a derivative profile. -/
def angularBetaTransition (β : ℝ) (d : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ v, ∫ l, d (angularBetaArgument x v l) ∂betaMeasure (1 - β) (2 * β) ∂betaMeasure β β

private theorem angularBetaArgument_mem {x v l : ℝ} (hx : x ∈ Icc (-1) 2)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hl : l ∈ Ioo (0 : ℝ) 1) : angularBetaArgument x v l ∈ Icc (-1) 2 := by
  have hv' : v ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hx' : 1 - x ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := (convex_Icc (-1 : ℝ) 2) hv' hx' (by linarith [hl.2] : 0 ≤ 1 - l) hl.1.le (by ring : 1 - l + l = 1)
  simpa [angularBetaArgument, smul_eq_mul] using h

private theorem angularBeta_incr_exponent {β l : ℝ} (hl : l ∈ Ioo 0 1) :
    l ^ (-1 - β) * l = l ^ (-β) := by
  calc
    _ = l ^ (-1 - β) * l ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hl.1, show -1 - β + 1 = -β by ring]

private theorem angularBeta_incr_derivative_exponent {β l : ℝ} (hl : l ∈ Ioo 0 1) :
    (l ^ (-1 - β) * (1 - l) ^ (β - 1)) * ((1 - l) ^ β * l) =
      l ^ (-β) * (1 - l) ^ (2 * β - 1) := by
  have hρ : 0 < 1 - l := sub_pos.mpr hl.2
  calc
    _ = (l ^ (-1 - β) * l) * ((1 - l) ^ (β - 1) * (1 - l) ^ β) := by ring
    _ = _ := by
      rw [angularBeta_incr_exponent hl, ← Real.rpow_add hρ, show β - 1 + β = 2 * β - 1 by ring]

private theorem norm_angularBeta_difference_le {β M x v l : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hM : 0 ≤ M) {K d : ℝ → ℂ} (hK : ∀ u ∈ Icc (-1 : ℝ) 2, ‖K u‖ ≤ M)
    (hD : ∀ u ∈ Icc (-1 : ℝ) 2, ‖d u‖ ≤ M) (hd : ∀ u, HasDerivAt K (d u) u)
    (hx : x ∈ Icc (-1 : ℝ) 2) (hv : v ∈ Ioo (0 : ℝ) 1) (hl : l ∈ Ioo (0 : ℝ) 1) :
    ‖K v - ((1 - l) ^ β : ℝ) • K (angularBetaArgument x v l)‖ ≤ 3 * M * l := by
  let u := angularBetaArgument x v l
  have hu := angularBetaArgument_mem hx hv hl
  have hv' : v ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hLip := (convex_Icc (-1 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hD hu hv'
  have hDist : ‖v - u‖ ≤ 2 * l := by
    have h : |v - 1 + x| ≤ 2 := abs_le.2 ⟨by linarith [hv.1, hx.1], by linarith [hv.2, hx.2]⟩
    rw [show v - u = l * (v - 1 + x) by unfold u angularBetaArgument; ring, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hl.1.le, mul_comm 2]
    exact mul_le_mul_of_nonneg_left h hl.1.le
  have hρ₀ : 0 ≤ 1 - l := sub_nonneg.mpr hl.2.le
  have hρ₁ : 1 - l ≤ 1 := by linarith [hl.1]
  have hPos : 0 ≤ 1 - (1 - l) ^ β := sub_nonneg.mpr (Real.rpow_le_one hρ₀ hρ₁ hβ.le)
  have hScale : 1 - (1 - l) ^ β ≤ l := by linarith [Real.self_le_rpow_of_le_one hρ₀ hρ₁ hβ₁.le]
  have hSplit : K v - ((1 - l) ^ β : ℝ) • K u =
      (K v - K u) + (1 - (1 - l) ^ β : ℝ) • K u := by
    rw [sub_smul, one_smul]
    abel
  rw [hSplit]
  calc
    _ ≤ ‖K v - K u‖ + ‖(1 - (1 - l) ^ β : ℝ) • K u‖ := norm_add_le _ _
    _ ≤ M * (2 * l) + l * M := by
      rw [norm_smul, Real.norm_of_nonneg hPos]
      exact add_le_add (hLip.trans (mul_le_mul_of_nonneg_left hDist hM))
        (mul_le_mul hScale (hK u hu) (norm_nonneg _) hl.1.le)
    _ = _ := by ring

private theorem hasDerivAt_angularBeta_difference {β x v l : ℝ} {K d : ℝ → ℂ}
    (hd : ∀ t, HasDerivAt K (d t) t) :
    HasDerivAt (fun t => K v - ((1 - l) ^ β : ℝ) • K (angularBetaArgument t v l))
      (((1 - l) ^ β * l : ℝ) • d (angularBetaArgument x v l)) x := by
  have hU : HasDerivAt (fun t => angularBetaArgument t v l) (-l) x := by
    have h := ((((hasDerivAt_id x).const_sub 1).const_mul l).const_add ((1 - l) * v))
    simpa [angularBetaArgument] using h
  have h := (((hd (angularBetaArgument x v l)).scomp x hU).const_smul ((1 - l) ^ β)).const_sub (K v)
  convert h using 1
  · rfl
  · simp only [neg_smul, smul_neg, neg_neg, smul_smul]

theorem hasDerivAt_angularBetaOperator {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) {K d : ℝ → ℂ}
    (hK : Continuous K) (hD : Continuous d) (hd : ∀ t, HasDerivAt K (d t) t)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivAt (angularBetaOperator β K)
      (((Real.Gamma β : ℂ) ^ 2)⁻¹ * ∫ v in Ioo (0 : ℝ) 1,
        angularBetaWeight β β v • ∫ l in Ioo (0 : ℝ) 1,
          angularBetaWeight (1 - β) (2 * β) l • d (angularBetaArgument x v l)) x := by
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let μ := ν.prod ν
  let B := angularBetaWeight β β
  let C := angularBetaWeight (1 - β) (2 * β)
  let S := Ioo (-1 : ℝ) 2
  let F (t : ℝ) (p : ℝ × ℝ) : ℂ := B p.1 •
    (p.2 ^ (-1 - β) * (1 - p.2) ^ (β - 1) : ℝ) •
      (K p.1 - ((1 - p.2) ^ β : ℝ) • K (angularBetaArgument t p.1 p.2))
  let G (t : ℝ) (p : ℝ × ℝ) : ℂ := B p.1 • C p.2 • d (angularBetaArgument t p.1 p.2)
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hD.continuousOn
  let M := max 0 (max M₁ M₂)
  have hM : 0 ≤ M := le_max_left _ _
  have hMK (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 2) : ‖K u‖ ≤ M :=
    (hM₁ u hu).trans ((le_max_left M₁ M₂).trans (le_max_right _ _))
  have hMD (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 2) : ‖d u‖ ≤ M :=
    (hM₂ u hu).trans ((le_max_right M₁ M₂).trans (le_max_right _ _))
  have hν : ∀ᵐ p : ℝ × ℝ ∂μ, p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      ((ae_restrict_mem measurableSet_Ioo).mono fun a ha =>
        (ae_restrict_mem measurableSet_Ioo).mono fun b hb => ⟨ha, hb⟩)
  have hBI : Integrable B ν := integrableOn_angularBetaWeight hβ hβ
  have hCI : Integrable C ν := integrableOn_angularBetaWeight (sub_pos.mpr hβ₁) (by positivity)
  have hFI : Integrable (fun p : ℝ × ℝ => (3 * M) * (B p.1 * angularBetaWeight (1 - β) β p.2)) μ :=
    (hBI.mul_prod (integrableOn_angularBetaWeight (sub_pos.mpr hβ₁) hβ)).const_mul _
  have hGI : Integrable (fun p : ℝ × ℝ => M * (B p.1 * C p.2)) μ := (hBI.mul_prod hCI).const_mul _
  have hFM (t : ℝ) : Measurable (F t) := by
    unfold F angularBetaArgument
    have hB : Measurable B := measurable_angularBetaWeight β β
    have hK₀ := hK.measurable
    fun_prop
  have hGM (t : ℝ) : Measurable (G t) := by
    unfold G angularBetaArgument
    have hB : Measurable B := measurable_angularBetaWeight β β
    have hC : Measurable C := measurable_angularBetaWeight _ _
    have hD₀ := hD.measurable
    fun_prop
  have hFint (t : ℝ) (ht : t ∈ Icc (-1) 2) : Integrable (F t) μ := by
    refine hFI.mono' (hFM t).aestronglyMeasurable ?_
    filter_upwards [hν] with p hp
    have hTd : 0 ≤ p.2 ^ (-1 - β) * (1 - p.2) ^ (β - 1) :=
      mul_nonneg (Real.rpow_nonneg hp.2.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hp.2.2.le) _)
    have hBp : 0 ≤ B p.1 := angularBetaWeight_nonneg hp.1
    unfold F
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hBp, Real.norm_of_nonneg hTd]
    have hE := norm_angularBeta_difference_le hβ hβ₁ hM hMK hMD hd ht hp.1 hp.2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hTd) hBp).trans_eq ?_
    have hP : angularBetaWeight (1 - β) β p.2 = p.2 ^ (-β) * (1 - p.2) ^ (β - 1) := by
      unfold angularBetaWeight
      rw [show 1 - β - 1 = -β by ring]
    rw [hP, ← angularBeta_incr_exponent (β := β) hp.2]
    ring
  have hGBound : ∀ᵐ p ∂μ, ∀ t ∈ S, ‖G t p‖ ≤ M * (B p.1 * C p.2) := by
    filter_upwards [hν] with p hp t ht
    have hu := angularBetaArgument_mem (Ioo_subset_Icc_self ht) hp.1 hp.2
    unfold G
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (angularBetaWeight_nonneg hp.1 : 0 ≤ B p.1),
      Real.norm_of_nonneg (angularBetaWeight_nonneg hp.2 : 0 ≤ C p.2)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMD _ hu) (angularBetaWeight_nonneg hp.2))
      (angularBetaWeight_nonneg hp.1)).trans_eq (by ring)
  have hFDer : ∀ᵐ p ∂μ, ∀ t ∈ S, HasDerivAt (fun t => F t p) (G t p) t := by
    filter_upwards [hν] with p hp t _
    have h := ((hasDerivAt_angularBeta_difference (β := β) (x := t) (v := p.1) (l := p.2) hd).const_smul
      (p.2 ^ (-1 - β) * (1 - p.2) ^ (β - 1))).const_smul (B p.1)
    change HasDerivAt (B p.1 • ((p.2 ^ (-1 - β) * (1 - p.2) ^ (β - 1)) •
      (fun t => K p.1 - ((1 - p.2) ^ β : ℝ) • K (angularBetaArgument t p.1 p.2)))) (G t p) t
    have hC' : C p.2 = p.2 ^ (-β) * (1 - p.2) ^ (2 * β - 1) := by
      unfold C angularBetaWeight
      rw [show 1 - β - 1 = -β by ring]
    simpa only [G, hC', smul_smul, angularBeta_incr_derivative_exponent hp.2] using h
  have hxS : x ∈ S := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIntDer := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := G)
    (Ioo_mem_nhds hxS.1 hxS.2) (Eventually.of_forall fun t => (hFM t).aestronglyMeasurable)
    (hFint x (Ioo_subset_Icc_self hxS)) (hGM x).aestronglyMeasurable hGBound hGI hFDer
  have hFub (t : ℝ) (ht : t ∈ S) :
      angularBetaOperator β K t = ((Real.Gamma β : ℂ) ^ 2)⁻¹ * ∫ p, F t p ∂μ := by
    unfold angularBetaOperator angularBetaIncrement
    rw [integral_prod _ (hFint t (Ioo_subset_Icc_self ht))]
    simp only [F, B, angularBetaWeight, angularBetaArgument, integral_smul]
    rfl
  have hn : ∀ᶠ t in 𝓝 x, t ∈ S := Ioo_mem_nhds hxS.1 hxS.2
  have hD₁ := (hIntDer.2.const_mul (((Real.Gamma β : ℂ) ^ 2)⁻¹)).congr_of_eventuallyEq
    (hn.mono fun t ht => hFub t ht)
  rw [integral_prod _ hIntDer.1] at hD₁
  simpa only [G, B, C, integral_smul] using hD₁

/-- The derivative is the exact beta Markov transition, multiplied by the square of the seed. -/
theorem hasDerivAt_angularBetaOperator_transition {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    {K d : ℝ → ℂ} (hK : Continuous K) (hD : Continuous d) (hd : ∀ t, HasDerivAt K (d t) t)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivAt (angularBetaOperator β K)
      (((Real.Gamma (1 - β) / (β * Real.Gamma β) : ℝ) : ℂ) * angularBetaTransition β d x) x := by
  have h := hasDerivAt_angularBetaOperator hβ hβ₁ hK hD hd hx
  have hβ' : 0 < 1 - β := sub_pos.mpr hβ₁
  have h₂β : 0 < 2 * β := by positivity
  have hInner (v : ℝ) : (∫ l in Ioo (0 : ℝ) 1,
      angularBetaWeight (1 - β) (2 * β) l • d (angularBetaArgument x v l)) =
      beta (1 - β) (2 * β) • ∫ l, d (angularBetaArgument x v l) ∂betaMeasure (1 - β) (2 * β) :=
    integral_angularBetaWeight_eq_betaMeasure hβ' h₂β _
  simp_rw [hInner, integral_angularBetaWeight_eq_betaMeasure hβ hβ] at h
  have hFactor : (∫ v, beta (1 - β) (2 * β) • ∫ l,
      d (angularBetaArgument x v l) ∂betaMeasure (1 - β) (2 * β) ∂betaMeasure β β) =
      beta (1 - β) (2 * β) • angularBetaTransition β d x := by
    rw [integral_smul, angularBetaTransition]
  rw [hFactor, smul_smul] at h
  refine h.congr_deriv ?_
  rw [Complex.real_smul, ← mul_assoc, mul_comm (((Real.Gamma β : ℂ) ^ 2)⁻¹), ← div_eq_mul_inv]
  norm_cast
  rw [angularBetaDerivativeNormalization hβ hβ₁]

end LevyProbe
