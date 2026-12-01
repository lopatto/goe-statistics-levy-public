module

public import Limiting.AngularWeightedProfile
public import Limiting.AngularCoefficientHolder
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform weighted angular-profile regularity for inverse cavity
 denominators on a positive half-plane. -/

@[expose] public section
noncomputable section

open Set
open scoped NNReal

namespace LevyProbe

/-- A reciprocal of a positive-real-part denominator lies in the angular half-plane. -/
def angularReciprocal (z : ℂ) (hz : 0 ≤ z.re) : AngularHalfPlane :=
  ⟨z⁻¹, by rw [Complex.inv_re]; exact div_nonneg hz (Complex.normSq_nonneg _)⟩

private theorem norm_angularPairing_inverse_lower {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : δ ≤ z.re) (x : ℝ) :
    δ*‖z⁻¹‖^2 ≤ ‖angularPairing z⁻¹ (normalizedAngularDirection x)‖ := by
  have hz₀ : z ≠ 0 := by
    intro h
    have hh := hδ.trans_le hz
    simp [h] at hh
  have hNormSq : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz₀
  calc
    _ = δ/(Complex.normSq z) := by
      rw [norm_inv, inv_pow, Complex.sq_norm, div_eq_mul_inv]
    _ ≤ (z⁻¹).re := by
      rw [Complex.inv_re]
      exact div_le_div_of_nonneg_right hz hNormSq.le
    _ = (angularPairing z⁻¹ (normalizedAngularDirection x)).re :=
      (re_angularPairing_normalizedAngularDirection _ _).symm
    _ ≤ _ := Complex.re_le_norm _

private theorem inverse_angular_rpow_first {p δ U V : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hδ : 0 < δ) (hU : 0 < U) (hCap : U ≤ δ⁻¹) (hV : δ*U^2 ≤ V) :
    V^(p-1)*U^2 ≤ δ^(-p-1) := by
  have hU₂ : 0 < U^2 := sq_pos_of_pos hU
  have hδ₀ : 0 ≤ δ := hδ.le
  have hPow := Real.rpow_le_rpow_of_nonpos (mul_pos hδ hU₂) hV (sub_nonpos.mpr hp₁.le)
  calc
    _ ≤ (δ*U^2)^(p-1)*U^2 := mul_le_mul_of_nonneg_right hPow hU₂.le
    _ = δ^(p-1)*U^(2*p) := by
      rw [Real.mul_rpow hδ₀ hU₂.le]
      nth_rw 1 2 [← Real.rpow_two U]
      rw [← Real.rpow_mul hU.le, mul_assoc, ← Real.rpow_add hU]
      congr 2
      ring
    _ ≤ δ^(p-1)*(δ⁻¹)^(2*p) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hU.le hCap (by positivity)) (Real.rpow_nonneg hδ₀ _)
    _ = _ := by
      rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hδ]
      congr 1
      ring

private theorem inverse_angular_rpow_second {p r δ U V q : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < r+p-1) (hδ : 0 < δ)
    (hU : 0 < U) (hCap : U ≤ δ⁻¹) (hq : 0 ≤ q) (hV : δ*U^2 ≤ V) (hVq : U*q ≤ V) :
    q^r*V^(p-2)*U^3 ≤ δ^(-p-1) := by
  by_cases hq₀ : q = 0
  · rw [hq₀, Real.zero_rpow hr.ne', zero_mul, zero_mul]
    exact Real.rpow_nonneg hδ.le _
  have hq₁ : 0 < q := lt_of_le_of_ne hq (Ne.symm hq₀)
  have hUV : 0 < δ*U^2 := mul_pos hδ (sq_pos_of_pos hU)
  have hV₀ : 0 < V := hUV.trans_le hV
  have hW : p+r-2 ≤ 0 := by linarith
  have hA := Real.rpow_le_rpow_of_nonpos (mul_pos hU hq₁) hVq (neg_nonpos.mpr hr.le)
  have hB := Real.rpow_le_rpow_of_nonpos hUV hV hW
  have hUexp : 0 ≤ 2*p+r-1 := by linarith only [hp,hs]
  calc
    _ = q^r*(V^(-r)*V^(p+r-2))*U^3 := by
      rw [← Real.rpow_add hV₀, show -r+(p+r-2) = p-2 by ring]
    _ ≤ q^r*((U*q)^(-r)*(δ*U^2)^(p+r-2))*U^3 := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hU.le _)
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hq _)
      exact mul_le_mul hA hB (Real.rpow_nonneg hV₀.le _) (Real.rpow_nonneg (mul_nonneg hU.le hq) _)
    _ = δ^(p+r-2)*U^(2*p+r-1) := by
      rw [Real.mul_rpow hU.le hq, Real.mul_rpow hδ.le (sq_nonneg _), ← Real.rpow_two U,
        ← Real.rpow_mul hU.le, ← Real.rpow_natCast]
      calc
        _ = (q^r*q^(-r))*δ^(p+r-2)*(U^(-r)*U^(2*(p+r-2))*U^(3 : ℝ)) := by ring_nf
        _ = _ := by
          rw [← Real.rpow_add hq₁, add_neg_cancel, Real.rpow_zero, one_mul,
            ← Real.rpow_add hU, ← Real.rpow_add hU]
          congr 2
          ring
    _ ≤ δ^(p+r-2)*(δ⁻¹)^(2*p+r-1) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hU.le hCap hUexp) (Real.rpow_nonneg hδ.le _)
    _ = _ := by
      rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hδ]
      congr 1
      ring

private theorem angularInverse_parameterBounds {p r δ M : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < r+p-1)
    (hδ : 0 < δ) (hM : 0 ≤ M) {z d : ℂ} (hz : δ ≤ z.re) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hd : ‖d‖ ≤ M*‖z⁻¹‖^2) :
    ‖angularValueParameterDerivative p z⁻¹ x d‖ ≤ p*δ^(-p-1)*M ∧
    ‖angularWeightedParameterDerivative p r z⁻¹ x d‖ ≤ (2*p*(2-p))*δ^(-p-1)*M := by
  let u := normalizedAngularDirection x
  let A := angularPairing z⁻¹ u
  let U := ‖z⁻¹‖
  let V := ‖A‖
  let q := angularCenterWeight x
  have hz₀ : z ≠ 0 := by
    intro h
    have hh := hδ.trans_le hz
    simp [h] at hh
  have hU : 0 < U := norm_pos_iff.mpr (inv_ne_zero hz₀)
  have hCap : U ≤ δ⁻¹ := by
    rw [show U = ‖z‖⁻¹ by simp only [U,norm_inv]]
    exact (inv_le_inv₀ (hδ.trans_le (hz.trans (Complex.re_le_norm z))) hδ).mpr
      (hz.trans (Complex.re_le_norm z))
  have hV : δ*U^2 ≤ V := norm_angularPairing_inverse_lower hδ hz x
  have hV₀ : 0 < V := (mul_pos hδ (sq_pos_of_pos hU)).trans_le hV
  have hq : 0 ≤ q := abs_nonneg _
  have hq₁ : q ≤ 1 := angularCenterWeight_le_one hx
  have hVq : U*q ≤ V := norm_angularPairing_normalizedAngularDirection_ge _ hq₁
  have hOne := inverse_angular_rpow_first hp hp₁ hδ hU hCap hV
  have hTwo := inverse_angular_rpow_second hp hp₁ hr hr₁ hs hδ hU hCap hq hV hVq
  have hVal (a : ℝ) : ‖angularValueParameterDerivative a z⁻¹ x d‖ ≤ |a| * V^(a-1)*‖d‖ :=
    norm_angularValueParameterDerivative_le a z⁻¹ d hx
  have hD₁ : V^(p-1)*‖d‖ ≤ δ^(-p-1)*M := by
    calc
      _ ≤ V^(p-1)*(M*U^2) := mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hV₀.le _)
      _ = (V^(p-1)*U^2)*M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hOne hM
  constructor
  · calc
      _ ≤ |p| * V^(p-1)*‖d‖ := hVal p
      _ = p*(V^(p-1)*‖d‖) := by rw [abs_of_pos hp, mul_assoc]
      _ ≤ p*(δ^(-p-1)*M) := mul_le_mul_of_nonneg_left hD₁ hp.le
      _ = _ := by ring
  · have hqPow : q^r ≤ 1 :=
      (Real.rpow_le_rpow hq hq₁ hr.le).trans_eq (Real.one_rpow _)
    have hTerm₁ : q^r*‖d‖*V^(p-1) ≤ δ^(-p-1)*M := by
      calc
        _ = q^r*(V^(p-1)*‖d‖) := by ring
        _ ≤ V^(p-1)*‖d‖ := mul_le_of_le_one_left (by positivity) hqPow
        _ ≤ _ := hD₁
    have hTerm₂ : q^r*‖d‖*U*V^(p-2) ≤ δ^(-p-1)*M := by
      calc
        _ = (q^r*U*V^(p-2))*‖d‖ := by ring
        _ ≤ (q^r*U*V^(p-2))*(M*U^2) := mul_le_mul_of_nonneg_left hd (by positivity)
        _ = (q^r*V^(p-2)*U^3)*M := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hTwo hM
    calc
      _ ≤ 2*p*q^r*‖d‖*(V^(p-1)+(1-p)*U*V^(p-2)) :=
        norm_angularWeightedParameterDerivative_le hp.le hp₁.le z⁻¹ d hx
      _ = 2*p*(q^r*‖d‖*V^(p-1)+(1-p)*(q^r*‖d‖*U*V^(p-2))) := by ring
      _ ≤ 2*p*(δ^(-p-1)*M+(1-p)*(δ^(-p-1)*M)) := mul_le_mul_of_nonneg_left
        (add_le_add hTerm₁ (mul_le_mul_of_nonneg_left hTerm₂ (sub_nonneg.mpr hp₁.le))) (by positivity)
      _ = _ := by ring


private theorem angularInverse_pointwise_lipschitz {p r δ : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < r+p-1)
    (hδ : 0 < δ) {z w : ℂ} (hz : δ ≤ z.re) (hw : δ ≤ w.re) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖angularPowerProfile p z⁻¹ x-angularPowerProfile p w⁻¹ x‖ ≤ p*δ^(-p-1)*‖z-w‖ ∧
    ‖angularWeightedPowerDerivative p r z⁻¹ x-angularWeightedPowerDerivative p r w⁻¹ x‖ ≤
      (2*p*(2-p))*δ^(-p-1)*‖z-w‖ := by
  let γ := angularCoefficientSegment w z
  let W (t : ℝ) : ℂ := (γ t)⁻¹
  let D (t : ℝ) : ℂ := -((γ t)^2)⁻¹*(z-w)
  let M := ‖z-w‖
  have hγ (t : ℝ) (ht : t ∈ Icc 0 1) : δ ≤ (γ t).re :=
    le_re_angularCoefficientSegment hw hz ht
  have hW (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt W (D t) t := by
    have hγ₁ : HasDerivAt γ (z-w) t := hasDerivAt_angularCoefficientSegment w z t
    have hγ₀ : γ t ≠ 0 := by
      intro h
      have hh := hδ.trans_le (hγ t ht)
      simp [h] at hh
    have h := ((hasDerivAt_inv hγ₀).complexToReal_fderiv).comp_hasDerivAt t hγ₁
    simpa only [W,D,Function.comp_def,smul_apply,one_apply_eq_self,smul_eq_mul] using h
  have hA (t : ℝ) (ht : t ∈ Icc 0 1) :
      angularPairing (W t) (normalizedAngularDirection x) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.2
    left
    rw [re_angularPairing_normalizedAngularDirection]
    change 0 < ((γ t)⁻¹).re
    rw [Complex.inv_re]
    have hR := hδ.trans_le (hγ t ht)
    have hN : γ t ≠ 0 := fun h => by simp [h] at hR
    exact div_pos hR (Complex.normSq_pos.mpr hN)
  have hBounds (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖angularValueParameterDerivative p (W t) x (D t)‖ ≤ p*δ^(-p-1)*M ∧
      ‖angularWeightedParameterDerivative p r (W t) x (D t)‖ ≤ (2*p*(2-p))*δ^(-p-1)*M := by
    exact angularInverse_parameterBounds hp hp₁ hr hr₁ hs hδ (norm_nonneg _)
      (hγ t ht) hx (by simp only [D,norm_mul,norm_neg,norm_inv,norm_pow,inv_pow,mul_comm,le_refl])
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hW0 : W 0 = w⁻¹ := by simp [W,γ]
  have hW1 : W 1 = z⁻¹ := by simp [W,γ]
  constructor
  · have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hasDerivAt_angularPowerProfile_parameter (p := p) (hW t ht) (hA t ht)).hasDerivWithinAt)
      (fun t ht => (hBounds t ht).1) h0 h1
    simpa only [hW0,hW1,sub_zero,norm_one,mul_one,M] using h
  · have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hasDerivAt_angularWeightedPowerDerivative_parameter (p := p) (r := r)
        (hW t ht) (hA t ht)).hasDerivWithinAt) (fun t ht => (hBounds t ht).2) h0 h1
    simpa only [hW0,hW1,sub_zero,norm_one,mul_one,M] using h

/-- `g1g2near`: in the weighted angular profile norm, subtracting inverse
cavity denominators with real parts at least `δ` costs `δ^(-1-p)`. -/
theorem norm_angularWeightedProfilePair_inverse_sub_le {p r δ : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < r+p-1)
    (hδ : 0 < δ) {z w : ℂ} (hz : δ ≤ z.re) (hw : δ ≤ w.re) :
    ‖angularWeightedProfilePair hp hp₁ hr hs (angularReciprocal z (hδ.le.trans hz))-
      angularWeightedProfilePair hp hp₁ hr hs (angularReciprocal w (hδ.le.trans hw))‖ ≤
      max p (2*p*(2-p))*δ^(-p-1)*‖z-w‖ := by
  let A := angularWeightedProfilePair hp hp₁ hr hs (angularReciprocal z (hδ.le.trans hz))
  let B := angularWeightedProfilePair hp hp₁ hr hs (angularReciprocal w (hδ.le.trans hw))
  let F := δ^(-p-1)*‖z-w‖
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hApprox₁ : ‖A.1-B.1‖ ≤ p*F := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hp.le hF)).2 fun x => ?_
    change ‖angularPowerProfile p z⁻¹ x-angularPowerProfile p w⁻¹ x‖ ≤ p*F
    simpa only [F,mul_assoc] using (angularInverse_pointwise_lipschitz hp hp₁ hr hr₁ hs hδ hz hw x.property).1
  have hC : 0 ≤ 2*p*(2-p) := by have h := sub_pos.mpr (hp₁.trans one_lt_two); positivity
  have hApprox₂ : ‖A.2-B.2‖ ≤ (2*p*(2-p))*F := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hC hF)).2 fun x => ?_
    change ‖angularWeightedPowerDerivative p r z⁻¹ x-angularWeightedPowerDerivative p r w⁻¹ x‖ ≤
      (2*p*(2-p))*F
    simpa only [F,mul_assoc] using (angularInverse_pointwise_lipschitz hp hp₁ hr hr₁ hs hδ hz hw x.property).2
  change max ‖A.1-B.1‖ ‖A.2-B.2‖ ≤ _
  rw [mul_assoc]
  exact max_le (hApprox₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hF))
    (hApprox₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hF))

/-- Baseline profile cap from the real-part lower bound. -/
theorem norm_angularWeightedProfilePair_inverse_le {p r δ : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r) (hs : 0 < r+p-1)
    (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ z.re) :
    ‖angularWeightedProfilePair hp hp₁ hr hs (angularReciprocal z (hδ.le.trans hz))‖ ≤
      max 1 (2*p)*δ^(-p) := by
  have hn : δ ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have h := norm_angularWeightedProfilePair_le hp hp₁ hr hs (angularReciprocal z (hδ.le.trans hz))
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (le_max_left _ _)))
  change ‖z⁻¹‖^p ≤ _
  rw [norm_inv, ← Real.rpow_neg_eq_inv_rpow]
  exact Real.rpow_le_rpow_of_nonpos hδ hn (neg_nonpos.mpr hp.le)

end LevyProbe
