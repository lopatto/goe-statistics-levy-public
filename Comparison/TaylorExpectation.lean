module

public import Comparison.SiteJet
public import Comparison.ConditionalRemainder
import Comparison.SiteMoments
import Comparison.SiteVelocityBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Exact conditional Taylor decomposition for one upper-triangular site. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The degree-two Taylor error of the first site derivative. -/
def firstSiteTaylorError (H : ℝ → ℝ) (g : ℝ) : ℝ :=
  deriv H g - (deriv H 0 + g * iteratedDeriv 2 H 0 + (g^2/2) * iteratedDeriv 3 H 0)

/-- The degree-one Taylor error of the second site derivative. -/
def secondSiteTaylorError (H : ℝ → ℝ) (l : ℝ) : ℝ :=
  iteratedDeriv 2 H l - (iteratedDeriv 2 H 0 + l * iteratedDeriv 3 H 0)

/-- The translation from the large-only start to the removed start is exactly Λ. -/
theorem removedSiteStart_eq_addAtSite_largeSiteStart {α : ℝ} {n : ℕ} (p : Cutoffs α)
    (law : EntryLaw α) (γ : ℝ) (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n) :
    removedSiteStart p law γ xw k =
      addAtSite (largeSiteStart p law γ xw k) k (siteLambda p xw.1 k) := by
  funext l
  by_cases hl : l = k
  · subst l
    simp [removedSiteStart, largeSiteStart, addAtSite, siteLambda]
  · simp [removedSiteStart, largeSiteStart, addAtSite, hl]

/-- `l:vanish`, `rureplace2`, `Proofm1`: after the centered coefficients
cancel, the conditional site derivative is the sum of two Taylor errors and
the exact variance discrepancy at the large-only start. -/
theorem integral_siteTaylor_decomposition {α : ℝ} {n m : ℕ} (hn : 0 < n)
    (p : Cutoffs α) (law : EntryLaw α) (label : UpperIndex n → Bool)
    (hp : 0 < jointWithGOE law n (labelClass p label))
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n) (hη : ∀ a, 0 < η a)
    (k : UpperIndex n) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) (ht : gaussianTime p law n ≤ 1)
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) :
    let μ := conditionalLabelLaw p law label
    let H (x : UpperEntries n) := F ∘ projectedSiteCoordinates x k E η proj i j
    let D (xw : UpperEntries n × UpperEntries n) := removedSiteStart p law γ xw k
    let U (xw : UpperEntries n × UpperEntries n) := largeSiteStart p law γ xw k
    let V (xw : UpperEntries n × UpperEntries n) := siteNormalizedVelocity p law γ xw k
    let Γ (xw : UpperEntries n × UpperEntries n) := siteGamma p law γ xw k
    let Λ (xw : UpperEntries n × UpperEntries n) := siteLambda p xw.1 k
    let Y (xw : UpperEntries n × UpperEntries n) := Real.sqrt (gaussianTime p law n) * xw.2 k
    let a := γ*Real.sqrt (1-γ^2)
    let v := (if label k then 0 else gaussianTime p law n / n) -
      gaussianTime p law n * (goeCoordinateVariance k : ℝ)
    (∫ xw, V xw * deriv (H (D xw)) (Γ xw) ∂μ) =
      (∫ xw, V xw * firstSiteTaylorError (H (D xw)) (Γ xw) ∂μ) +
        a * v * (∫ xw, iteratedDeriv 2 (H (U xw)) 0 ∂μ) -
        a * (∫ xw, (Y xw)^2 * secondSiteTaylorError (H (U xw)) (Λ xw) ∂μ) := by
  intro μ H D U V Γ Λ Y a v
  let Ω := UpperEntries n × UpperEntries n
  let B (r : ℕ) (x : UpperEntries n) := iteratedDeriv r (H x) 0
  let poly (r : ℕ) (xw : Ω) := Γ xw ^ r * V xw
  let C₁ (xw : Ω) := B 1 (D xw) * V xw
  let C₂ (xw : Ω) := B 2 (D xw) * Γ xw * V xw
  let C₃ (xw : Ω) := B 3 (D xw) * Γ xw ^ 2 * V xw
  let C_U (xw : Ω) := B 2 (U xw) * Γ xw * V xw
  let C_Λ (xw : Ω) := B 3 (U xw) * Λ xw * (Y xw)^2
  let R₁ (xw : Ω) := V xw * firstSiteTaylorError (H (D xw)) (Γ xw)
  let R₂ (xw : Ω) := (Y xw)^2 * secondSiteTaylorError (H (U xw)) (Λ xw)
  let Raw (xw : Ω) := V xw * deriv (H (D xw)) (Γ xw)
  have hmB (r : ℕ) (hr : r ≤ 3) : Measurable (B r) := by
    let f (xr : UpperEntries n × ℝ) := iteratedDeriv r (H xr.1) xr.2
    let φ (x : UpperEntries n) := (x, (0:ℝ))
    have hM : Measurable f := measurable_iteratedDeriv_siteTest_at_parameter k E η proj i j hη r
      (F := F) (hF.of_le (Nat.cast_le.mpr hr))
    have hφ : Measurable φ := measurable_id.prodMk measurable_const
    change Measurable (f ∘ φ)
    exact hM.comp hφ
  have hbnd (r : ℕ) (hr : r ≤ 3) : ∃ C : ℝ, ∀ x, ‖B r x‖ ≤ C := by
    obtain ⟨C, _, hC⟩ := exists_uniform_iteratedDeriv_siteTest_bound p law k E η proj i j hη r
      (hF.of_le (Nat.cast_le.mpr hr))
    exact ⟨C, fun x => hC x 0⟩
  have hmD : Measurable D := measurable_removed_site_start p law γ k
  have hmU : Measurable U := measurable_large_site_start p law γ k
  have hmΓ : Measurable Γ := measurable_siteGamma p law γ k
  have hmV : Measurable V := measurable_siteNormalizedVelocity p law γ k
  have hmΛ : Measurable Λ := measurable_siteLambda p k hn
  have hmY : Measurable Y := measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)
  have hPolyInt (r : ℕ) : Integrable (poly r) μ := by
    refine (integrable_conditionalLabelLaw_one_add_abs_goe_pow p law label k hp (r+1)).mono'
      (((hmΓ.pow_const r).mul hmV).aestronglyMeasurable) (Filter.Eventually.of_forall fun xw => ?_)
    have hAmp := comparisonSite_amplitude_bounds p law hn hγ xw k ht
    have hΓ := hAmp.1.trans hAmp.2.2.1
    have hV := hAmp.2.1.trans hAmp.2.2.1
    rw [show poly r xw = Γ xw^r*V xw from rfl, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hΓ _) hV (abs_nonneg _) (by positivity)
  have hY2 : Integrable (fun xw : Ω => (Y xw)^2) μ := by
    refine (integrable_conditionalLabelLaw_one_add_abs_goe_pow p law label k hp 2).mono'
      ((hmY.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun xw => ?_)
    have hAmp := comparisonSite_amplitude_bounds p law hn hγ xw k ht
    have hY : |Y xw| ≤ 1+|xw.2 k| := (le_add_of_nonneg_left (abs_nonneg _)).trans hAmp.2.2.1
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hY _
  have hΛY : Integrable (fun xw : Ω => Λ xw * (Y xw)^2) μ :=
    hY2.bdd_mul (c := 1) hmΛ.aestronglyMeasurable (Filter.Eventually.of_forall fun xw =>
      (comparisonSite_amplitude_bounds p law hn hγ xw k ht).2.2.2)
  have lift {z : Ω → UpperEntries n} (hz : Measurable z) {P : Ω → ℝ} (hP : Integrable P μ)
      (r : ℕ) (hr : r ≤ 3) : Integrable (fun xw : Ω => B r (z xw) * P xw) μ := by
    obtain ⟨C, hC⟩ := hbnd r hr
    exact hP.bdd_mul (c := C) ((hmB r hr).comp hz).aestronglyMeasurable (Filter.Eventually.of_forall fun xw => hC (z xw))
  have hC₁ : Integrable C₁ μ := by simpa only [C₁, poly, pow_zero, one_mul] using lift hmD (hPolyInt 0) 1 (by decide)
  have hC₂ : Integrable C₂ μ := by simpa only [C₂, poly, pow_one, mul_assoc] using lift hmD (hPolyInt 1) 2 (by decide)
  have hC₃ : Integrable C₃ μ := by simpa only [C₃, poly, mul_assoc] using lift hmD (hPolyInt 2) 3 le_rfl
  have hCU : Integrable C_U μ := by simpa only [C_U, poly, pow_one, mul_assoc] using lift hmU (hPolyInt 1) 2 (by decide)
  have hCΛ : Integrable C_Λ μ := by simpa only [C_Λ, mul_assoc] using lift hmU hΛY 3 le_rfl
  have hY2D := lift hmD hY2 2 (by decide)
  have hY2U := lift hmU hY2 2 (by decide)
  have hraw : Integrable Raw μ := integrable_weighted_siteTestDerivative p law label hp E η proj i j hη γ k
    (hF.of_le (by norm_num))
  have hR₁ (xw : Ω) : Raw xw = R₁ xw + (C₁ xw + C₂ xw + (1/2)*C₃ xw) := by
    simp only [Raw, R₁, C₁, C₂, C₃, B, firstSiteTaylorError, iteratedDeriv_one]
    ring
  have hR₂ (xw : Ω) : R₂ xw = (B 2 (D xw) * (Y xw)^2 - B 2 (U xw) * (Y xw)^2) - C_Λ xw := by
    have hshift : B 2 (D xw) = iteratedDeriv 2 (H (U xw)) (Λ xw) := by
      change iteratedDeriv 2 (H (removedSiteStart p law γ xw k)) 0 = _
      rw [removedSiteStart_eq_addAtSite_largeSiteStart p law γ xw k]
      simpa only [H, zero_add] using iteratedDeriv_siteTest_addAtSite (U xw) k E η proj i j F 2 (Λ xw) 0
    simp only [R₂, C_Λ, secondSiteTaylorError, ← hshift, B]
    ring
  have hR₁Int : Integrable R₁ μ := (hraw.sub ((hC₁.add hC₂).add (hC₃.const_mul (1/2)))).congr
    (Filter.Eventually.of_forall fun xw => by simp only [Pi.add_apply, Pi.sub_apply]; rw [hR₁]; ring)
  have hR₂Int : Integrable R₂ μ := ((hY2D.sub hY2U).sub hCΛ).congr
    (Filter.Eventually.of_forall fun xw => by simpa only [Pi.sub_apply] using (hR₂ xw).symm)
  have hC₁zero : (∫ xw, C₁ xw ∂μ) = 0 := by
    obtain ⟨C, hC⟩ := hbnd 1 (by decide)
    exact integral_conditionalLabelLaw_removed_normalizedVelocity_zero p law label γ k hp (hmB 1 (by decide)) hC
  have hC₃zero : (∫ xw, C₃ xw ∂μ) = 0 := by
    obtain ⟨C, hC⟩ := hbnd 3 le_rfl
    exact integral_conditionalLabelLaw_removed_gamma_sq_mul_normalizedVelocity_zero p law label γ k hp (hmB 3 le_rfl) hC
  have hCΛzero : (∫ xw, C_Λ xw ∂μ) = 0 :=
    integral_conditionalLabelLaw_large_mul_middle_noise_sq_zero p law label γ k hn hp (hmB 3 le_rfl)
  have hCUmean : (∫ xw, C_U xw ∂μ) = a * v * (∫ xw, B 2 (U xw) ∂μ) := by
    obtain ⟨C, hC⟩ := hbnd 2 (by decide)
    exact integral_conditionalLabelLaw_large_gamma_mul_normalizedVelocity p law label γ k hn hp (hmB 2 (by decide)) hC
  have hC₂pt (xw : Ω) : C₂ xw = C_U xw - a * (R₂ xw + C_Λ xw) := by
    have h := siteGamma_mul_normalizedVelocity_removed_eq_large_add p law γ k (B := B 2) hn xw
    change C₂ xw = C_U xw + a*(Y xw)^2*(B 2 (U xw)-B 2 (D xw)) at h
    rw [h, hR₂]
    ring
  have hC₂mean : (∫ xw, C₂ xw ∂μ) = a * v * (∫ xw, B 2 (U xw) ∂μ) - a * ∫ xw, R₂ xw ∂μ := by
    have heq : C₂ = fun xw => C_U xw - a*(R₂ xw+C_Λ xw) := funext hC₂pt
    rw [heq]
    have hs := integral_sub hCU ((hR₂Int.add hCΛ).const_mul a)
    simp only [Pi.add_apply] at hs
    rw [hs, integral_const_mul, integral_add hR₂Int hCΛ, hCUmean, hCΛzero, add_zero]
  change (∫ xw, Raw xw ∂μ) = (∫ xw, R₁ xw ∂μ) + a * v * (∫ xw, B 2 (U xw) ∂μ) - a * ∫ xw, R₂ xw ∂μ
  simp_rw [hR₁]
  have hsum₁ := integral_add hR₁Int ((hC₁.add hC₂).add (hC₃.const_mul (1/2)))
  have hsum₂ := integral_add (hC₁.add hC₂) (hC₃.const_mul (1/2))
  simp only [Pi.add_apply] at hsum₁ hsum₂
  rw [hsum₁, hsum₂, integral_add hC₁ hC₂, integral_const_mul, hC₁zero, hC₃zero, mul_zero, add_zero,
    zero_add, hC₂mean]
  ring

/-- Upper bounds for the two Taylor errors and the large-start second
derivative control the actual conditional site contribution. -/
theorem abs_integral_siteTaylor_le {α : ℝ} {n m : ℕ} (hn : 0 < n)
    (p : Cutoffs α) (law : EntryLaw α) (label : UpperIndex n → Bool)
    (hp : 0 < jointWithGOE law n (labelClass p label))
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n) (hη : ∀ a, 0 < η a)
    (k : UpperIndex n) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) (ht : gaussianTime p law n ≤ 1)
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {A₁ A₂ L : ℝ} :
    let μ := conditionalLabelLaw p law label
    let H (x : UpperEntries n) := F ∘ projectedSiteCoordinates x k E η proj i j
    let D (xw : UpperEntries n × UpperEntries n) := removedSiteStart p law γ xw k
    let U (xw : UpperEntries n × UpperEntries n) := largeSiteStart p law γ xw k
    let V (xw : UpperEntries n × UpperEntries n) := siteNormalizedVelocity p law γ xw k
    let Γ (xw : UpperEntries n × UpperEntries n) := siteGamma p law γ xw k
    let Λ (xw : UpperEntries n × UpperEntries n) := siteLambda p xw.1 k
    let Y (xw : UpperEntries n × UpperEntries n) := Real.sqrt (gaussianTime p law n) * xw.2 k
    |∫ xw, V xw * firstSiteTaylorError (H (D xw)) (Γ xw) ∂μ| ≤ A₁ →
    |∫ xw, (Y xw)^2 * secondSiteTaylorError (H (U xw)) (Λ xw) ∂μ| ≤ A₂ →
    |∫ xw, iteratedDeriv 2 (H (U xw)) 0 ∂μ| ≤ L →
    |∫ xw, V xw * deriv (H (D xw)) (Γ xw) ∂μ| ≤
      A₁+A₂+2*(gaussianTime p law n/n)*(if label k = true ∨ k.1.1 = k.1.2 then 1 else 0)*L := by
  intro μ H D U V Γ Λ Y h₁ h₂ hU
  let a := γ*Real.sqrt (1-γ^2)
  let v := (if label k then 0 else gaussianTime p law n / n) -
    gaussianTime p law n * (goeCoordinateVariance k : ℝ)
  let e₁ := ∫ xw, V xw * firstSiteTaylorError (H (D xw)) (Γ xw) ∂μ
  let e₂ := ∫ xw, (Y xw)^2 * secondSiteTaylorError (H (U xw)) (Λ xw) ∂μ
  let u₂ := ∫ xw, iteratedDeriv 2 (H (U xw)) 0 ∂μ
  let w := 2*(gaussianTime p law n/n)*(if label k = true ∨ k.1.1 = k.1.2 then 1 else 0)
  have hdecomp : (∫ xw, V xw * deriv (H (D xw)) (Γ xw) ∂μ) = e₁ + a*v*u₂ - a*e₂ :=
    integral_siteTaylor_decomposition hn p law label hp E η proj i j hη k hγ ht hF
  have h_sqrt : Real.sqrt (1-γ^2) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (sub_le_self (1:ℝ) (sq_nonneg γ))
  have ha : |a| ≤ 1 := by
    rw [show a = γ*Real.sqrt (1-γ^2) from rfl, abs_of_nonneg (mul_nonneg hγ.1 (Real.sqrt_nonneg _))]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hγ.2).trans h_sqrt
  have hv : |v| ≤ w := abs_siteVarianceDifference_le p law hn label k hp
  have hCov : |a*v*u₂| ≤ w*L := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ |v| * |u₂| := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) ha) (abs_nonneg _)
      _ ≤ _ := mul_le_mul hv hU (abs_nonneg _) ((abs_nonneg _).trans hv)
  have hRep : |a * e₂| ≤ A₂ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans h₂
  rw [hdecomp]
  calc
    _ ≤ |e₁ + a*v*u₂| + |a * e₂| := by
      rw [sub_eq_add_neg, ← abs_neg (a*e₂)]
      exact abs_add_le _ _
    _ ≤ (|e₁| + |a*v*u₂|) + |a * e₂| := add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by linarith only [h₁, hCov, hRep]

end LevyProbe
