module

public import EntryLaw.SmallAlphaExpectationBudget
public import Limiting.AngularInverseRegularity

/-! L¹ comparison of the weighted angular profiles of inverse cavity
denominators, including the exceptional events in Section 8. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace LevyProbe

private theorem integral_le_of_good_small_events {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : Integrable F μ)
    {G D : Set Ω} (hG : MeasurableSet G) (hD : MeasurableSet D)
    {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : ∀ x ∈ G, x ∉ D → F x ≤ c) (h₂ : ∀ x ∈ G, F x ≤ a)
    (h₃ : ∀ x, F x ≤ b) :
    (∫ x, F x ∂μ) ≤ c+a*μ.real D+b*μ.real Gᶜ := by
  let A := D.indicator (fun _ : Ω => a)
  let B := Gᶜ.indicator (fun _ : Ω => b)
  have hA₀ (x : Ω) : 0 ≤ A x := indicator_nonneg (fun _ _ => ha) x
  have hB₀ (x : Ω) : 0 ≤ B x := indicator_nonneg (fun _ _ => hb) x
  have hAI : Integrable A μ := (integrable_const _).indicator hD
  have hBI : Integrable B μ := (integrable_const _).indicator hG.compl
  have hCI : Integrable (fun _ : Ω => c) μ := integrable_const c
  have hPt (x : Ω) : F x ≤ c+A x+B x := by
    by_cases hx : x ∈ G
    · by_cases hd : x ∈ D
      · rw [show A x = a from indicator_of_mem hd _]
        linarith only [h₂ x hx,hc,hB₀ x]
      · linarith only [h₁ x hx hd,hA₀ x,hB₀ x]
    · rw [show B x = b from indicator_of_mem hx _]
      linarith only [h₃ x,hc,hA₀ x]
  calc
    _ ≤ ∫ x, c+A x+B x ∂μ := integral_mono hF ((hCI.add hAI).add hBI) hPt
    _ = _ := by
      have h₁I : (∫ x, c+A x+B x ∂μ) = (∫ x, c+A x ∂μ) + ∫ x, B x ∂μ :=
        integral_add (hCI.add hAI) hBI
      have h₂I : (∫ x, c+A x ∂μ) = (∫ _ : Ω, c ∂μ) + ∫ x, A x ∂μ :=
        integral_add hCI hAI
      rw [h₁I,h₂I]
      have huniv : μ.real (Set.univ : Set Ω) = 1 := by simp [Measure.real]
      rw [integral_const, huniv, one_smul]
      simp only [A,B,integral_indicator_const _ hD,integral_indicator_const _ hG.compl,smul_eq_mul]
      ring

/-- The weighted angular profile of an inverse denominator as a Bochner integrand. -/
def inverseAngularProfile {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r)
    (hs : 0 < r+p-1) (z : AngularHalfPlane) : AngularProfilePair :=
  angularWeightedProfilePair hp hp₁ hr hs (angularReciprocal z.val z.property)

theorem stronglyMeasurable_inverseAngularProfile {Ω : Type*} [MeasurableSpace Ω]
    {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r) (hs : 0 < r+p-1)
    {A : Ω → AngularHalfPlane} (hA : Measurable A) :
    StronglyMeasurable (fun x => inverseAngularProfile hp hp₁ hr hs (A x)) := by
  have hRecip : Measurable (fun z : AngularHalfPlane => angularReciprocal z.val z.property) :=
    (measurable_inv.comp measurable_subtype_coe).subtype_mk
  exact (continuous_angularWeightedProfilePair hp hp₁ hr hs).stronglyMeasurable.comp_measurable (hRecip.comp hA)

theorem integrable_inverseAngularProfile_of_re_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {p r η : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : 0 < r) (hs : 0 < r+p-1) (hη : 0 < η) {A : Ω → ℂ} (hA : Measurable A)
    (hLo : ∀ x, η ≤ (A x).re) :
    Integrable (fun x => inverseAngularProfile hp hp₁ hr hs ⟨A x,hη.le.trans (hLo x)⟩) μ := by
  let F (x : Ω) := inverseAngularProfile hp hp₁ hr hs ⟨A x,hη.le.trans (hLo x)⟩
  have hMeas : StronglyMeasurable F := stronglyMeasurable_inverseAngularProfile hp hp₁ hr hs hA.subtype_mk
  refine (integrable_const (max 1 (2*p)*η^(-p))).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  exact norm_angularWeightedProfilePair_inverse_le hp hp₁ hr hs hη (hLo x)

/-- The comparison of averaged angular functions from `expectationsst` and
`siestimate2`, expressed in the continuous value/weighted derivative norm. -/
theorem norm_integral_inverseAngularProfile_difference_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Ω → ℂ} (hA : Measurable A) (hB : Measurable B)
    {p r η ℓ v : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r) (hr₁ : r < 1)
    (hs : 0 < r+p-1) (hη : 0 < η) (hℓ : 0 < ℓ) (hv : 0 ≤ v)
    (hLo : ∀ x, η ≤ (A x).re ∧ η ≤ (B x).re)
    {G : Set Ω} (hG : MeasurableSet G) (hHi : ∀ x ∈ G, ℓ ≤ (A x).re ∧ ℓ ≤ (B x).re) :
    let FA (x : Ω) := inverseAngularProfile hp hp₁ hr hs ⟨A x,hη.le.trans (hLo x).1⟩
    let FB (x : Ω) := inverseAngularProfile hp hp₁ hr hs ⟨B x,hη.le.trans (hLo x).2⟩
    ‖(∫ x, FA x ∂μ)-(∫ x, FB x ∂μ)‖ ≤
      max p (2*p*(2-p))*ℓ^(-p-1)*v +
      2*max 1 (2*p)*ℓ^(-p)*μ.real {x | v ≤ ‖A x-B x‖} +
      2*max 1 (2*p)*η^(-p)*μ.real Gᶜ := by
  intro FA FB
  let D : Set Ω := {x | v ≤ ‖A x-B x‖}
  let C := max p (2*p*(2-p))
  let K := max 1 (2*p)
  let F (x : Ω) := ‖FA x-FB x‖
  have hD : MeasurableSet D := measurableSet_le measurable_const ((hA.sub hB).norm)
  have hAI : Integrable FA μ := integrable_inverseAngularProfile_of_re_ge μ hp hp₁ hr hs hη hA (fun x => (hLo x).1)
  have hBI : Integrable FB μ := integrable_inverseAngularProfile_of_re_ge μ hp hp₁ hr hs hη hB (fun x => (hLo x).2)
  have hFI : Integrable F μ := (hAI.sub hBI).norm
  have hC : 0 ≤ C := hp.le.trans (le_max_left _ _)
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hSmall (x : Ω) (hx : x ∈ G) (hxd : x ∉ D) : F x ≤ C*ℓ^(-p-1)*v := by
    have hh := hHi x hx
    have hNorm := norm_angularWeightedProfilePair_inverse_sub_le hp hp₁ hr hr₁ hs hℓ hh.1 hh.2
    exact hNorm.trans (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hxd)) (by positivity))
  have hCap (x : Ω) {d : ℝ} (hd : 0 < d) (h : d ≤ (A x).re ∧ d ≤ (B x).re) : F x ≤ 2*K*d^(-p) := by
    have hA' : ‖FA x‖ ≤ K*d^(-p) := norm_angularWeightedProfilePair_inverse_le hp hp₁ hr hs hd h.1
    have hB' : ‖FB x‖ ≤ K*d^(-p) := norm_angularWeightedProfilePair_inverse_le hp hp₁ hr hs hd h.2
    exact (norm_sub_le _ _).trans ((add_le_add hA' hB').trans_eq (by ring))
  rw [← integral_sub hAI hBI]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_le_of_good_small_events μ hFI hG hD (by positivity) (by positivity) (by positivity)
    hSmall (fun x hx => hCap x hℓ (hHi x hx)) (fun x => hCap x hη (hLo x))


/-- The three inverse angular profiles for the retained diagonal, stable
replacement, and full Schur denominators at a single site. -/
def singleCavityInverseProfiles {α β r : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (hη : 0 < η) (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hs : 0 < r+β-1) (x : UpperIndex n → ℝ × ℝ) :
    AngularProfilePair × AngularProfilePair × AngularProfilePair :=
  let d := singleCavityDenominators p i E η x
  let h := singleCavityDenominators_re_ge p i E η hη x
  (inverseAngularProfile hβ hβ₁ hr hs ⟨d.1,hη.le.trans h.1⟩,
    inverseAngularProfile hβ hβ₁ hr hs ⟨d.2.1,hη.le.trans h.2.1⟩,
    inverseAngularProfile hβ hβ₁ hr hs ⟨d.2.2,hη.le.trans h.2.2⟩)

/-- The angular parts of `expectationsst` and `siestimate2` in the weighted
profile norm, with the actual Γ normalization and exact comparison rates. -/
theorem eventually_smallAlpha_angular_cavity_moments {α s ε : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hε : ε ∈ Ioc 0 1)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N) (E η : ℝ) (hη : 0 < η), η ≤ ε⁻¹ →
      (N : ℝ)^(ε-s/α) ≤ η →
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂(removedLawAtCutoff p law N)) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂(removedLawAtCutoff p law N)) ≤ ε⁻¹ →
      let β := α/2
      let r := 1-β+s
      let hβ : 0 < β := by dsimp only [β]; linarith [hα.1]
      let hβ₁ : β < 1 := by dsimp only [β]; linarith [hα.2]
      let hr : 0 < r := by dsimp only [r]; linarith [hs.1]
      let hSum : 0 < r+β-1 := by dsimp only [r]; linarith [hs.1]
      let P := coupledUpperPairs law N
      let Λ := singleCavityInverseProfiles p i E η hη hβ hβ₁ hr hSum
      let Γ := Real.Gamma (1-β)
      ‖Γ • ((∫ x, (Λ x).2.2 ∂P)-(∫ x, (Λ x).1 ∂P))‖ ≤ K*(Real.log N)^K*((N : ℝ)*η^2)^(-α/8) ∧
      ‖Γ • ((∫ x, (Λ x).1 ∂P)-(∫ x, (Λ x).2.1 ∂P))‖ ≤ K*(Real.log N)^K*(N : ℝ)^(-4*removalComparisonExponent p) := by
  let β := α/2
  let r := 1-β+s
  let a := max β (2*β*(2-β))
  let b := max 1 (2*β)
  let Γ := Real.Gamma (1-β)
  have hβ : 0 < β := by dsimp only [β]; linarith [hα.1]
  have hβ₁ : β < 1 := by dsimp only [β]; linarith [hα.2]
  have hr : 0 < r := by dsimp only [r]; linarith [hs.1]
  have hr₁ : r < 1 := by dsimp only [r,β]; linarith [hs.2]
  have hs' : 0 < r+β-1 := by dsimp only [r]; linarith [hs.1]
  have ha : 0 ≤ a := hβ.le.trans (le_max_left _ _)
  have hb : 0 ≤ b := zero_le_one.trans (le_max_left _ _)
  obtain ⟨K,hK,hBudget⟩ := eventually_smallAlpha_cavity_expectationBudget hα hs hε hβ.le ha hb p law
  let C := max K (|Γ| * K)
  have hC : 0 < C := hK.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [hBudget,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with N hBudget hLog
  intro i j E η hη hHt hHeight hMean hSecond β' r' hβ' hβ₁' hr' hSum P Λ Γ'
  obtain ⟨ℓ,v₁,v₂,hℓ,hv₁,hv₂,hBudget₁,hBudget₂⟩ := hBudget i j E η hη hHt hHeight hMean hSecond
  let D := singleCavityDenominators p i E η
  let A (x : UpperIndex N → ℝ × ℝ) := (D x).1
  let B (x : UpperIndex N → ℝ × ℝ) := (D x).2.1
  let F (x : UpperIndex N → ℝ × ℝ) := (D x).2.2
  let G := cavityDenominatorsGood p ∅ i E η ℓ
  have hG := measurableSet_cavityDenominatorsGood p ∅ i E η ℓ hη.ne'
  have hDM := measurable_singleCavityDenominators p i E η hη.ne'
  have hAM : Measurable A := hDM.fst
  have hBM : Measurable B := hDM.snd.fst
  have hFM : Measurable F := hDM.snd.snd
  have hBase := singleCavityDenominators_re_ge p i E η hη
  have hLo₁ (x) : η ≤ (F x).re ∧ η ≤ (A x).re := ⟨(hBase x).2.2,(hBase x).1⟩
  have hLo₂ (x) : η ≤ (A x).re ∧ η ≤ (B x).re := ⟨(hBase x).1,(hBase x).2.1⟩
  have hHi₁ (x) (hx : x ∈ G) : ℓ ≤ (F x).re ∧ ℓ ≤ (A x).re := ⟨hx.2.2,hx.1⟩
  have hHi₂ (x) (hx : x ∈ G) : ℓ ≤ (A x).re ∧ ℓ ≤ (B x).re := ⟨hx.1,hx.2.1⟩
  have hI₁ : ‖(∫ x, (Λ x).2.2 ∂P)-(∫ x, (Λ x).1 ∂P)‖ ≤ K*(Real.log N)^K*((N : ℝ)*η^2)^(-α/8) :=
    (norm_integral_inverseAngularProfile_difference_le P hFM hAM hβ hβ₁ hr hr₁ hs' hη hℓ hv₁ hLo₁ hG hHi₁).trans hBudget₁
  have hI₂ : ‖(∫ x, (Λ x).1 ∂P)-(∫ x, (Λ x).2.1 ∂P)‖ ≤ K*(Real.log N)^K*(N : ℝ)^(-4*removalComparisonExponent p) :=
    (norm_integral_inverseAngularProfile_difference_le P hAM hBM hβ hβ₁ hr hr₁ hs' hη hℓ hv₂ hLo₂ hG hHi₂).trans hBudget₂
  have hLog' : 1 ≤ Real.log N := hLog
  have hKle : K ≤ C := le_max_left _ _
  have hCΓ : |Γ| * K ≤ C := le_max_right _ _
  have hScale {v : AngularProfilePair} {e : ℝ} (he : 0 ≤ e) (hv : ‖v‖ ≤ K*(Real.log N)^K*e) :
      ‖Γ • v‖ ≤ C*(Real.log N)^C*e := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ |Γ| * (K*(Real.log N)^K*e) := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      _ = (|Γ| * K)*(Real.log N)^K*e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hCΓ
        (Real.rpow_le_rpow_of_exponent_le hLog' hKle) (by positivity) hC.le) he
  exact ⟨hScale (by positivity) hI₁,hScale (by positivity) hI₂⟩

end LevyProbe
