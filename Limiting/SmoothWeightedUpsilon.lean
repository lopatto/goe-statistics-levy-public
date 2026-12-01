module

public import Limiting.AngularBetaDerivativeBound
public import Limiting.AngularBetaGraphValue
public import Limiting.AngularBetaTransitionContinuous
public import Limiting.AngularSegmentGraph
public import Limiting.AngularSmoothRadialBounds

/-! The actual angular operator and its uniform norm estimate on smooth positive profiles. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

theorem continuous_angularSmoothRadial {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) {h : ℂ}
    (hh : 0 ≤ h.re) {H d : ℝ → ℂ} (hH : Continuous H) (hd : Continuous d)
    (hDer : ∀ x, HasDerivAt H (d x) x) : Continuous (angularSmoothRadial β a h H) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_angularSmoothRadial hβ ha hh hH hd hDer x).continuousAt

/-- The differentiated beta operator's exact scalar coefficient. -/
def angularBetaDerivativeCoefficient (β : ℝ) : ℂ :=
  ((Real.Gamma (1 - β) / (β * Real.Gamma β) : ℝ) : ℂ)

theorem hasDerivAt_angularBetaOperator_smoothRadial {β a : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (ha : 0 < a) {h : ℂ} (hh : 0 ≤ h.re)
    {H d : ℝ → ℂ} (hH : Continuous H) (hd : Continuous d) (hDer : ∀ x, HasDerivAt H (d x) x)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivAt (angularBetaOperator β (angularSmoothRadial β a h H))
      (angularBetaDerivativeCoefficient β * angularBetaTransition β (angularSmoothRadialDerivative β a h H d) x) x :=
  hasDerivAt_angularBetaOperator_transition hβ hβ₁ (continuous_angularSmoothRadial hβ ha hh hH hd hDer)
    (continuous_angularSmoothRadialDerivative hβ ha hh hH hd hDer)
    (hasDerivAt_angularSmoothRadial hβ ha hh hH hd hDer) hx

/-- The angular transform on a smooth representative, including both output components. -/
def smoothWeightedUpsilonProfile {β r a : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r)
    (ha : 0 < a) {h : ℂ} (hh : 0 ≤ h.re) {H d : ℝ → ℂ}
    (hH : Continuous H) (hd : Continuous d) (hDer : ∀ x, HasDerivAt H (d x) x) : AngularProfilePair :=
  angularC1PairOnSegment hr
    (fun _ hx => (hasDerivAt_angularBetaOperator_smoothRadial hβ hβ₁ ha hh hH hd hDer hx).continuousAt.continuousWithinAt)
    ((continuousOn_angularBetaTransition hβ hβ₁
      (continuous_angularSmoothRadialDerivative hβ ha hh hH hd hDer)).const_mul (angularBetaDerivativeCoefficient β))

theorem smoothWeightedUpsilonProfile_mem_graph {β r a : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) (ha : 0 < a) {h : ℂ} (hh : 0 ≤ h.re) {H d : ℝ → ℂ}
    (hH : Continuous H) (hd : Continuous d) (hDer : ∀ x, HasDerivAt H (d x) x) :
    smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh hH hd hDer ∈ angularWeightedGraphSpace hr₁ :=
  angularC1PairOnSegment_mem_graph hr hr₁ _ _ fun _ hx =>
    hasDerivAt_angularBetaOperator_smoothRadial hβ hβ₁ ha hh hH hd hDer (Ioo_subset_Icc_self hx)

theorem smoothWeightedUpsilonProfile_value_eq {β r a : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (ha : 0 < a) {z : ℂ} (hz : 0 ≤ z.im)
    {H d : ℝ → ℂ} (hH : Continuous H) (hd : Continuous d) (hDer : ∀ x, HasDerivAt H (d x) x)
    (hFloor : ∀ x ∈ Icc 0 1, a ≤ (H x).re) (x : AngularSegment) :
    (smoothWeightedUpsilonProfile hβ hβ₁ hr ha (h := -Complex.I*z) (by simpa [neg_mul, Complex.I_mul_re])
      hH hd hDer).1 x = angularUpsilonTransform β z (angularProfileHomogeneousExtension β (angularC1Pair hr hH hd))
        (normalizedAngularDirection x) := by
  let F := angularC1Pair hr hH hd
  change angularBetaOperator β (angularSmoothRadial β a (-Complex.I*z) H) x = _
  rw [angularUpsilonTransform_eq_angularBetaOperator hβ hz F (fun u => ha.trans_le (hFloor u u.property)) x.property]
  apply angularBetaOperator_congr_on_unit x.property
  intro u hu
  exact angularSmoothRadial_eq_of_re_ge (-Complex.I*z) F hu rfl (hFloor u hu)

/-- Bounded spectral parameters give the full mixed-norm Lipschitz estimate on
smooth positive profiles, with no bound on their weighted derivatives. -/
theorem exists_norm_smoothWeightedUpsilonProfile_sub_le_mixed {β r a M : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) (ha : 0 < a)
    (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {h : ℂ} (hh : 0 ≤ h.re), ‖h‖ ≤ M →
      ∀ {H d G e : ℝ → ℂ} (hH : Continuous H) (hd : Continuous d) (hHd : ∀ x, HasDerivAt H (d x) x)
        (hG : Continuous G) (he : Continuous e) (hGe : ∀ x, HasDerivAt G (e x) x),
        let F := angularC1Pair hr hH hd
        let F' := angularC1Pair hr hG he
        (∀ x ∈ Icc 0 1, a ≤ (H x).re) → (∀ x ∈ Icc 0 1, a ≤ (G x).re) →
          ‖smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh hH hd hHd -
            smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh hG he hGe‖ ≤
            L * (‖F - F'‖ + ‖(F-F').1‖ * ‖F'‖) := by
  obtain ⟨A, hA, hA'⟩ := exists_norm_angularSmoothRadial_sub_le hβ ha
  obtain ⟨C, hC, hC'⟩ := exists_norm_angularBetaOperator_le_of_weightedGraph hβ hβ₁ hr hr₁
  obtain ⟨D, hD, hD'⟩ := exists_norm_weighted_angularBetaTransition_le hβ hβ₁ hr hr₁
  let R₀ := radialMomentBound β a (β + β)
  let R₁ := radialMomentBound β a (β + 1 + β)
  let R₂ := radialMomentBound β a (β + β + β)
  have hR₀ : 0 ≤ R₀ := radialMomentBound_nonneg _ _ _
  have hR₁ : 0 ≤ R₁ := radialMomentBound_nonneg _ _ _
  have hR₂ : 0 ≤ R₂ := radialMomentBound_nonneg _ _ _
  let B := β * (2*M*R₁+R₀+R₂)
  have hB : 0 ≤ B := by unfold B; positivity
  let c := angularBetaDerivativeCoefficient β
  let L := max (C * max A B) (‖c‖ * D * B)
  refine ⟨L, by unfold L; positivity, ?_⟩
  intro h hh hhn H d G e hH hd hHd hG he hGe
  dsimp only
  intro hHfloor hGfloor
  let F := angularC1Pair hr hH hd
  let F' := angularC1Pair hr hG he
  let t₀ := ‖F - F'‖
  let v := ‖(F-F').1‖
  let t := t₀ + v*‖F'‖
  have ht : 0 ≤ t := by unfold t; positivity
  have ht₀ : t₀ ≤ t := le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hvt : v ≤ t := (le_max_left _ _).trans ht₀
  have hvG : v * ‖F'‖ ≤ t := le_add_of_nonneg_left (norm_nonneg _)
  let J := angularSmoothRadial β a h H
  let J' := angularSmoothRadial β a h G
  let P := angularSmoothRadialDerivative β a h H d
  let P' := angularSmoothRadialDerivative β a h G e
  have hJ : Continuous J := continuous_angularSmoothRadial hβ ha hh hH hd hHd
  have hJ' : Continuous J' := continuous_angularSmoothRadial hβ ha hh hG he hGe
  have hP : Continuous P := continuous_angularSmoothRadialDerivative hβ ha hh hH hd hHd
  have hP' : Continuous P' := continuous_angularSmoothRadialDerivative hβ ha hh hG he hGe
  let R := angularC1Pair hr hJ hP
  let R' := angularC1Pair hr hJ' hP'
  let Q := angularC1Pair hr (hJ.sub hJ') (hP.sub hP')
  have hR : R ∈ angularWeightedGraphSpace hr₁ :=
    angularC1Pair_mem_graph hr hr₁ hJ hP (hasDerivAt_angularSmoothRadial hβ ha hh hH hd hHd)
  have hR' : R' ∈ angularWeightedGraphSpace hr₁ :=
    angularC1Pair_mem_graph hr hr₁ hJ' hP' (hasDerivAt_angularSmoothRadial hβ ha hh hG he hGe)
  have hQ : Q ∈ angularWeightedGraphSpace hr₁ := by
    apply angularC1Pair_mem_graph hr hr₁ (hJ.sub hJ') (hP.sub hP')
    intro x
    exact ((hasDerivAt_angularSmoothRadial hβ ha hh hH hd hHd x).sub
      (hasDerivAt_angularSmoothRadial hβ ha hh hG he hGe x))
  have hFloor {x : ℝ} (hx : x ∈ Icc 0 1) : ‖H x - G x‖ ≤ v :=
    ((F-F').1).norm_coe_le_norm ⟨x,hx⟩
  have hDiff {x : ℝ} (hx : x ∈ Icc 0 1) : ‖(angularCenterWeight x ^ r : ℝ) • (d x-e x)‖ ≤ t₀ := by
    have h' : ‖(F-F').2 ⟨x,hx⟩‖ ≤ t₀ :=
      (((F-F').2).norm_coe_le_norm ⟨x,hx⟩).trans (le_max_right _ _)
    change ‖((angularCenterWeight x ^ r : ℝ) : ℂ) * d x - ((angularCenterWeight x ^ r : ℝ) : ℂ) * e x‖ ≤ t₀ at h'
    rwa [← mul_sub, ← Complex.real_smul] at h'
  have hE {x : ℝ} (hx : x ∈ Icc 0 1) : ‖(angularCenterWeight x ^ r : ℝ) • e x‖ ≤ ‖F'‖ := by
    rw [Complex.real_smul]
    exact (F'.2.norm_coe_le_norm ⟨x,hx⟩).trans (le_max_right _ _)
  have hVal {x : ℝ} (hx : x ∈ Icc 0 1) : ‖J x-J' x‖ ≤ A*t :=
    (hA' hh (hHfloor x hx) (hGfloor x hx)).trans (mul_le_mul_of_nonneg_left ((hFloor hx).trans hvt) hA)
  have hDW {x : ℝ} (hx : x ∈ Icc 0 1) : ‖(angularCenterWeight x ^ r : ℝ) • (P x-P' x)‖ ≤ B*t :=
    calc
      _ ≤ β * ((2*M*R₁*‖H x-G x‖ + R₀*‖(angularCenterWeight x ^ r : ℝ) • (d x-e x)‖) +
          ‖(angularCenterWeight x ^ r : ℝ) • e x‖*R₂*‖H x-G x‖) :=
        norm_weightedAngularSmoothRadialDerivative_sub_le_mixed hβ hr.le ha hM hh hhn
          hx (hHfloor x hx) (hGfloor x hx)
      _ ≤ β * ((2*M*R₁*v + R₀*t₀) + ‖F'‖*R₂*v) := by
        have hFv := hFloor hx
        have hFd := hDiff hx
        have hGd := hE hx
        gcongr
      _ = β * ((2*M*R₁*v + R₀*t₀) + R₂*(v*‖F'‖)) := by ring
      _ ≤ β * ((2*M*R₁*t + R₀*t) + R₂*t) := by gcongr
      _ = _ := by unfold B; ring
  have hQNorm : ‖Q‖ ≤ max A B*t := by
    have h₁ : ‖Q.1‖ ≤ (max A B)*t := (ContinuousMap.norm_le _ (by positivity)).2 fun x =>
      (hVal x.property).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
    have h₂ : ‖Q.2‖ ≤ (max A B)*t := (ContinuousMap.norm_le _ (by positivity)).2 fun x => by
      change ‖((angularCenterWeight (x : ℝ) ^ r : ℝ) : ℂ) * (P x-P' x)‖ ≤ _
      rw [← Complex.real_smul]
      exact (hDW x.property).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
    exact max_le h₁ h₂
  have hEqR : EqOn J (fun v => R.1 (clampAngularSegment v)) (Icc 0 1) := by
    intro v hv
    change J v = R.1 (clampAngularSegment v)
    rw [show clampAngularSegment v = ⟨v,hv⟩ from clampAngularSegment_coe ⟨v,hv⟩]
    rfl
  have hEqR' : EqOn J' (fun v => R'.1 (clampAngularSegment v)) (Icc 0 1) := by
    intro v hv
    change J' v = R'.1 (clampAngularSegment v)
    rw [show clampAngularSegment v = ⟨v,hv⟩ from clampAngularSegment_coe ⟨v,hv⟩]
    rfl
  have hEqQ : EqOn (fun v => J v-J' v) (fun v => Q.1 (clampAngularSegment v)) (Icc 0 1) := by
    intro v hv
    change J v - J' v = Q.1 (clampAngularSegment v)
    rw [show clampAngularSegment v = ⟨v,hv⟩ from clampAngularSegment_coe ⟨v,hv⟩]
    rfl
  let S := smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh hH hd hHd -
    smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh hG he hGe
  change max ‖S.1‖ ‖S.2‖ ≤ L*t
  apply max_le
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    change ‖angularBetaOperator β J x - angularBetaOperator β J' x‖ ≤ _
    rw [← angularBetaOperator_sub_of_weightedGraph hβ hβ₁ hr hr₁ x.property R R' hR hR' J J' hEqR hEqR']
    have h := (hC' x x.property Q hQ _ hEqQ).trans (mul_le_mul_of_nonneg_left hQNorm hC)
    exact (h.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    let w := angularCenterWeight (x : ℝ) ^ r
    change ‖(w : ℂ) * (c * angularBetaTransition β P x) - (w : ℂ) * (c * angularBetaTransition β P' x)‖ ≤ _
    rw [← mul_sub, ← mul_sub, ← angularBetaTransition_sub hβ hβ₁ hP hP' x.property]
    rw [← mul_assoc, mul_comm (w : ℂ) c, mul_assoc, norm_mul, ← Complex.real_smul]
    have h := hD' ((hP.sub hP').measurable) (mul_nonneg hB ht) (fun _ hx => hDW hx) x x.property
    have h' := mul_le_mul_of_nonneg_left h (norm_nonneg c)
    exact (h'.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)

/-- The explicit smooth realization is uniformly Lipschitz on a bounded positive slice. -/
theorem exists_norm_smoothWeightedUpsilonProfile_sub_le {β r a M K : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) (ha : 0 < a)
    (hM : 0 ≤ M) (hK : 0 ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {h : ℂ} (hh : 0 ≤ h.re), ‖h‖ ≤ M →
      ∀ {H d G e : ℝ → ℂ} (hH : Continuous H) (hd : Continuous d) (hHd : ∀ x, HasDerivAt H (d x) x)
        (hG : Continuous G) (he : Continuous e) (hGe : ∀ x, HasDerivAt G (e x) x),
        let F := angularC1Pair hr hH hd
        let F' := angularC1Pair hr hG he
        ‖F'‖ ≤ K → (∀ x ∈ Icc 0 1, a ≤ (H x).re) → (∀ x ∈ Icc 0 1, a ≤ (G x).re) →
          ‖smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh hH hd hHd -
            smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh hG he hGe‖ ≤ L * ‖F - F'‖ := by
  obtain ⟨L,hL,hLip⟩ := exists_norm_smoothWeightedUpsilonProfile_sub_le_mixed hβ hβ₁ hr hr₁ ha hM
  refine ⟨L*(1+K),by positivity,?_⟩
  intro h hh hhn H d G e hH hd hHd hG he hGe
  dsimp only
  intro hCap hHfloor hGfloor
  let F := angularC1Pair hr hH hd
  let F' := angularC1Pair hr hG he
  have h₁ : ‖(F-F').1‖ ≤ ‖F-F'‖ := le_max_left _ _
  have h₂ := mul_le_mul h₁ hCap (norm_nonneg _) (norm_nonneg _)
  apply (hLip hh hhn hH hd hHd hG he hGe hHfloor hGfloor).trans
  calc
    L * (‖F - F'‖ + ‖(F-F').1‖ * ‖F'‖) ≤ L * (‖F - F'‖ + ‖F-F'‖*K) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) hL
    _ = _ := by ring

end LevyProbe
