module

public import EntryLaw.SmallAlphaGaussianAngular
public import EntryLaw.SmallAlphaMomentInputs
public import EntryLaw.ConditionalKernel
public import Limiting.StableRowAngularMoment
public import Limiting.StableRowPolarMoment

/-! Disintegration of the original coupled entry array into the stable row
and its actual removed minor, and the exact frozen transform identities. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The stable row outside its pivot and the actual zero-padded removal minor. -/
def stableRowAndRemovalMinor {α : ℝ} (p : RemovalCutoff α) {n : ℕ} (i : Fin n)
    (x : UpperIndex n → ℝ × ℝ) : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n :=
  (fun j => stableEntryValue α n (x (rowUpperIndex i j)), zeroSites (removedFromPairs p x) {i})

theorem scaledStableMarginal_eq_map_stableEntryValue {α : ℝ} (law : EntryLaw α) (n : ℕ) :
    scaledStableMarginal α n (law.joint.map Prod.fst) = law.joint.map (stableEntryValue α n) := by
  unfold scaledStableMarginal
  rw [Measure.map_map (by fun_prop) measurable_fst]
  rfl

/-- The conditioning variable is the actual removed minor, rather than the
underlying noise pairs in its entries. Its law is independent of the scaled stable row. -/
theorem measurePreserving_stableRowAndRemovalMinor {α : ℝ} (p : RemovalCutoff α)
    (law : EntryLaw α) {n : ℕ} (i : Fin n) :
    let R := Measure.pi (fun _ : {j : Fin n // j ≠ i} =>
      scaledStableMarginal α n (law.joint.map Prod.fst))
    let Q := (removedLawAtCutoff p law n).map (fun x => zeroSites x {i})
    MeasurePreserving (stableRowAndRemovalMinor p i) (coupledUpperPairs law n) (R.prod Q) := by
  intro R Q
  let _ : IsProbabilityMeasure law.joint := law.probability
  let _ : IsProbabilityMeasure (law.joint.map Prod.fst) := law.stable.1
  let _ : IsProbabilityMeasure (scaledStableMarginal α n (law.joint.map Prod.fst)) :=
    isProbabilityMeasure_scaledStableMarginal α n _
  let _ : IsProbabilityMeasure R := by dsimp only [R]; infer_instance
  let J := {j : Fin n // j ≠ i}
  let M := {a : UpperIndex n // ¬ IncidentTo i a}
  let P₁ := Measure.pi (fun _ : Fin n => law.joint)
  let P₂ := Measure.pi (fun _ : M => law.joint)
  let pad (m : M → ℝ × ℝ) := paddedCavityMinor i (fun a => removalEntryValue p n (m a))
  have hPad : Measurable pad := (measurable_paddedCavityMinor i).comp (Measurable.of_eval fun a =>
    (measurable_removalEntryValue p n).comp (measurable_pi_apply a))
  let row (r : Fin n → ℝ × ℝ) (j : J) := stableEntryValue α n (r j)
  have hRow : MeasurePreserving row P₁ R := by
    let R₀ := Measure.pi (fun _ : J => law.joint)
    have hRestrict : MeasurePreserving (fun r : Fin n → ℝ × ℝ => fun j : J => r j) P₁ R₀ :=
      measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => law.joint) (fun j => j ≠ i))
    have hStable : MeasurePreserving (fun y : J → ℝ × ℝ => fun j => stableEntryValue α n (y j)) R₀ R := by
      refine ⟨Measurable.of_eval fun j => (measurable_stableEntryValue α n).comp (measurable_pi_apply j),?_⟩
      dsimp only [R₀,R]
      simp_rw [scaledStableMarginal_eq_map_stableEntryValue]
      exact Measure.pi_map_pi fun _ => (measurable_stableEntryValue α n).aemeasurable
    exact hStable.comp hRestrict
  have hPadLaw : MeasurePreserving pad P₂ (P₂.map pad) := ⟨hPad,rfl⟩
  have hRaw := (hRow.prod hPadLaw).comp (measurePreserving_coupledUpperPairs_row_minor law i)
  have hExact : MeasurePreserving (stableRowAndRemovalMinor p i) (coupledUpperPairs law n) (R.prod (P₂.map pad)) := by
    convert hRaw using 1
    funext x
    apply Prod.ext
    · rfl
    · let y := removedFromPairs p x
      have h := paddedCavityMinor_cavitySplit i y
      exact h.symm
  have hQ : P₂.map pad = Q := by
    have hx := measurePreserving_snd.comp hExact
    have hRemoved : (coupledUpperPairs law n).map (removedFromPairs p) = removedLawAtCutoff p law n :=
      map_coupledUpperPairs_removed p law n
    have hMR : Measurable (removedFromPairs p (n := n)) := measurable_removedFromPairs p n
    have hMZ : Measurable (fun y : UpperEntries n => zeroSites y {i}) := measurable_zeroSites {i}
    rw [← hx.map_eq]
    change (coupledUpperPairs law n).map ((fun y : UpperEntries n => zeroSites y {i}) ∘ removedFromPairs p) = Q
    rw [← Measure.map_map hMZ hMR,hRemoved]
  simpa only [hQ] using hExact

/-- Freeze the actual rotated diagonal coefficients at the removed minor. -/
def frozenStableCavityCoefficient {n : ℕ} (i : Fin n) (m : UpperEntries n) (E η : ℝ)
    (j : {j : Fin n // j ≠ i}) : ℂ := -Complex.I * diagonalResolvent m j E η

theorem frozenStableCavityCoefficient_re_pos {n : ℕ} (i : Fin n) (m : UpperEntries n)
    (E η : ℝ) (hη : 0 < η) (j : {j : Fin n // j ≠ i}) :
    0 < (frozenStableCavityCoefficient i m E η j).re := by
  simpa [frozenStableCavityCoefficient,Complex.mul_re] using diagonalResolvent_im_pos m j E η hη

/-- The frozen denominator represents exactly the coupled stable cavity sum
of the original removed minor. -/
theorem stableRowDenominator_stableRowAndRemovalMinor {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    let a := stableRowAndRemovalMinor p i x
    stableRowDenominator ((E : ℂ)+(η : ℂ)*Complex.I) (frozenStableCavityCoefficient i a.2 E η) a.1 =
      cavityDenominator E η (stableDiagonalCavitySum p x i E η) := by
  intro a
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  let f (j : {j : Fin n // j ≠ i}) := (stableEntryValue α n (x (rowUpperIndex i j)))^2 •
    minorResolvent (removedFromPairs p x) i E η j j
  change -Complex.I*z + (∑ j, frozenStableCavityCoefficient i a.2 E η j * ((a.1 j^2 : ℝ) : ℂ)) =
    -Complex.I*(z+∑ j, f j)
  rw [mul_add (-Complex.I) z (∑ j, f j), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [a,stableRowAndRemovalMinor,frozenStableCavityCoefficient,f]
  rw [minorResolvent_apply_eq_padded _ _ _ _ E η hη.ne']
  simp only [diagonalResolvent,Complex.real_smul]
  ring


/-- All three frozen transform identities on the actual minor carrier, with
the exact stable entry law and original dimension in the Gaussian exponent. -/
theorem stableCavity_frozen_transform_identities {α : ℝ} (hα : α ∈ Ioo 0 2)
    (law : EntryLaw α) {n : ℕ} (hn : 0 < n) (i : Fin n) (m : UpperEntries n)
    (E η : ℝ) (hη : 0 < η) {q : ℝ} (hq : 0 < q) {u : ℂ}
    (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) (hu₀ : 0 < u.re+u.im) :
    let J := {j : Fin n // j ≠ i}
    let R := Measure.pi (fun _ : J => scaledStableMarginal α n (law.joint.map Prod.fst))
    let G := Measure.pi (fun _ : J => gaussianReal 0 1)
    let A := frozenStableCavityCoefficient i m E η
    let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
    let D := stableRowDenominator z A
    let Z (g : J → ℝ) (v : ℂ) := stableRowGaussianArgument α (stableScale α) n
        (fun j => angularPairing (A j) v) g
    ((Real.Gamma (1-α/2) : ℂ)*∫ x, angularPairing (D x)⁻¹ u^((α/2 : ℝ) : ℂ) ∂R) =
      (∫ g, angularUpsilonTransform (α/2) z (Z g) u ∂G) ∧
    (∫ x, (D x)^((-q : ℝ) : ℂ) ∂R) =
      (Real.Gamma q : ℂ)⁻¹ * (∫ g, laplaceMoment (α/2) (q-1) z
        (stableRowLaplaceInput α (stableScale α) n A g) ∂G) ∧
    (∫ x, ((‖D x‖^(-q) : ℝ) : ℂ) ∂R) =
      (∫ g, angularAbsoluteMomentTransform (α/2) q z (Z g) ∂G) := by
  intro J R G A z D Z
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  have hσ := stableScale_pos hα
  have hA (j : J) : 0 < (A j).re := frozenStableCavityCoefficient_re_pos i m E η hη j
  refine ⟨?_,?_,?_⟩
  · exact integral_inverseAngle_scaledStableRow_eq_angularUpsilonTransform hα.1 hα.2 hσ
      law.stable hn hz A (fun j => Or.inr (hA j)) hu hu' hu₀
  · exact integral_inversePower_scaledStableRow hα.1 hα.2 hσ law.stable hn hz A (fun j => (hA j).le) hq
  · exact integral_abs_inversePower_scaledStableRow_eq_angularTransform hα.1 hα.2 hσ
      law.stable hn hz A (fun j => (hA j).le) hq


def stableCavitySplitDenominator {n : ℕ} (i : Fin n) (E η : ℝ)
    (rm : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) : ℂ :=
  stableRowDenominator ((E : ℂ)+(η : ℂ)*Complex.I) (frozenStableCavityCoefficient i rm.2 E η) rm.1

theorem measurable_stableCavitySplitDenominator {n : ℕ} (i : Fin n) (E η : ℝ)
    (hη : 0 < η) : Measurable (stableCavitySplitDenominator i E η) := by
  let J := {j : Fin n // j ≠ i}
  have hC (j : J) : Measurable (fun m : UpperEntries n => frozenStableCavityCoefficient i m E η j) :=
    ((continuous_resolventEntry j.val j.val E η hη.ne').const_mul (-Complex.I)).measurable
  have hR (j : J) : Measurable (fun rm : (J → ℝ) × UpperEntries n => rm.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  unfold stableCavitySplitDenominator stableRowDenominator
  refine Measurable.const_add ?_ _
  exact Finset.measurable_fun_sum _ fun j _ => ((hC j).comp measurable_snd).mul
    (Complex.continuous_ofReal.measurable.comp ((hR j).pow_const 2))

theorem stableCavitySplitDenominator_re_ge {n : ℕ} (i : Fin n) (E η : ℝ)
    (hη : 0 < η) (rm : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) :
    η ≤ (stableCavitySplitDenominator i E η rm).re := by
  have h := im_le_stableRowDenominator_re ((E : ℂ)+(η : ℂ)*Complex.I)
    (fun j => (frozenStableCavityCoefficient_re_pos i rm.2 E η hη j).le) rm.1
  simpa only [stableCavitySplitDenominator,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,
    Complex.ofReal_re,Complex.I_re,mul_one,mul_zero,add_zero,zero_add] using h

private theorem measurable_cpow_const_of_pos_re {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℂ} (hf : Measurable f) (h : ∀ x, 0 < (f x).re) (p : ℂ) :
    Measurable (fun x => (f x)^p) := by
  let S := {z : ℂ | 0 < z.re}
  let F (x : Ω) : S := ⟨f x,h x⟩
  have hF : Measurable F := hf.subtype_mk
  have hc : Continuous (fun z : S => (z.val)^p) := by
    apply continuous_iff_continuousAt.2
    intro z
    have hz : z.val ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl z.property)
    exact (Complex.hasStrictDerivAt_cpow_const hz).hasDerivAt.continuousAt.comp
      continuous_subtype_val.continuousAt
  exact hc.measurable.comp hF

/-- `psizu2`: the conditional expectation on the actual removed minor equals
the frozen angular transform averaged over the independent Gaussian row. -/
theorem condExp_stableCavityAngle_eq_gaussianTransform {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) {n : ℕ} (hn : 0 < n) (i : Fin n) (E η : ℝ) (hη : 0 < η)
    {u : ℂ} (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) (hu₀ : 0 < u.re+u.im) :
    let J := {j : Fin n // j ≠ i}
    let P := coupledUpperPairs law n
    let G := Measure.pi (fun _ : J => gaussianReal 0 1)
    let minor (x : UpperIndex n → ℝ × ℝ) := zeroSites (removedFromPairs p x) {i}
    let σMinor := MeasurableSpace.comap minor (inferInstance : MeasurableSpace (UpperEntries n))
    let Ψ (x : UpperIndex n → ℝ × ℝ) := (Real.Gamma (1-α/2) : ℂ) *
      (angularPairing (cavityDenominator E η (stableDiagonalCavitySum p x i E η))⁻¹ u)^((α/2 : ℝ) : ℂ)
    P[Ψ | σMinor] =ᵐ[P] fun x =>
      ∫ g, angularUpsilonTransform (α/2) ((E : ℂ)+(η : ℂ)*Complex.I)
        (fun v => stableRowGaussianArgument α (stableScale α) n
          (fun j => angularPairing (frozenStableCavityCoefficient i (minor x) E η j) v) g) u ∂G := by
  intro J P G minor
  dsimp only
  let Ψ (x : UpperIndex n → ℝ × ℝ) := (Real.Gamma (1-α/2) : ℂ) *
    (angularPairing (cavityDenominator E η (stableDiagonalCavitySum p x i E η))⁻¹ u)^((α/2 : ℝ) : ℂ)
  let R := Measure.pi (fun _ : J => scaledStableMarginal α n (law.joint.map Prod.fst))
  let Q := (removedLawAtCutoff p law n).map (fun y => zeroSites y {i})
  let split := stableRowAndRemovalMinor p i
  let D := stableCavitySplitDenominator i E η
  let W (rm : (J → ℝ) × UpperEntries n) := angularPairing (D rm)⁻¹ u
  let Γ := Real.Gamma (1-α/2)
  let H (rm : (J → ℝ) × UpperEntries n) := (Γ : ℂ)*(W rm)^((α/2 : ℝ) : ℂ)
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (by linarith [hα.2])
  have hCap rm : η ≤ (D rm).re := stableCavitySplitDenominator_re_ge i E η hη rm
  have hW (rm : (J → ℝ) × UpperEntries n) : 0 < (W rm).re := by
    unfold W
    rw [angularPairing_re,Complex.inv_re]
    have hD := (hη.trans_le (hCap rm))
    have hD₀ : D rm ≠ 0 := by intro h; simp [h] at hD
    exact mul_pos (div_pos hD (Complex.normSq_pos.mpr hD₀)) hu₀
  have hDM : Measurable D := measurable_stableCavitySplitDenominator i E η hη
  have hWM : Measurable W := by
    have hI := measurable_inv.comp hDM
    unfold W angularPairing
    exact (hI.mul_const _).add ((Complex.continuous_conj.measurable.comp hI).mul_const _)
  have hHM : StronglyMeasurable H :=
    ((measurable_cpow_const_of_pos_re hWM hW _).const_mul _).stronglyMeasurable
  let _ : IsProbabilityMeasure (law.joint.map Prod.fst) := law.stable.1
  let _ : IsProbabilityMeasure (scaledStableMarginal α n (law.joint.map Prod.fst)) :=
    isProbabilityMeasure_scaledStableMarginal α n _
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (measurable_zeroSites {i}).aemeasurable).2 inferInstance
  have hHI : Integrable H (R.prod Q) := by
    refine (integrable_const (Γ*(η⁻¹*(u.re+u.im))^(α/2))).mono' hHM.aestronglyMeasurable
      (ae_of_all _ fun rm => ?_)
    have hD := (hCap rm).trans (Complex.re_le_norm (D rm))
    have hN : ‖(D rm)⁻¹‖ ≤ η⁻¹ := by
      rw [norm_inv]
      exact (inv_le_inv₀ (hη.trans_le hD) hη).mpr hD
    have hh : ‖W rm‖ ≤ η⁻¹*(u.re+u.im) :=
      (angularPairing_norm_le hu hu').trans (mul_le_mul_of_nonneg_right hN hu₀.le)
    dsimp only [H]
    rw [norm_mul,Complex.norm_of_nonneg hΓ.le,Complex.norm_cpow_real]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hh (half_pos hα.1).le) hΓ.le
  have hMP : MeasurePreserving split P (R.prod Q) := measurePreserving_stableRowAndRemovalMinor p law i
  have hC := condExp_comap_minor_eq_product_kernel hMP hHM hHI
  have hEq : Ψ = H ∘ split := by
    funext x
    simp only [Ψ,H,W,Function.comp_apply]
    rw [show D (split x) = cavityDenominator E η (stableDiagonalCavitySum p x i E η) from
      stableRowDenominator_stableRowAndRemovalMinor p x i E η hη]
  change P[Ψ | MeasurableSpace.comap minor (inferInstance : MeasurableSpace (UpperEntries n))] =ᵐ[P] _
  rw [hEq]
  refine hC.trans (Filter.Eventually.of_forall fun x => ?_)
  change (∫ r, H (r,minor x) ∂R) = _
  dsimp only [H,W]
  rw [integral_const_mul]
  exact (stableCavity_frozen_transform_identities hα law hn i (minor x) E η hη
    (q := 1) zero_lt_one hu hu' hu₀).1


/-- `momentsi`: integrating over the law of the actual removed minor gives both
inverse-denominator moments as iterated Gaussian transform expectations. -/
theorem integral_coupledStableCavity_moments_eq_gaussian {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) {n : ℕ} (hn : 0 < n) (i : Fin n) (E η : ℝ)
    (hη : 0 < η) {q : ℝ} (hq : 0 < q) :
    let J := {j : Fin n // j ≠ i}
    let P := coupledUpperPairs law n
    let Q := (removedLawAtCutoff p law n).map (fun x => zeroSites x {i})
    let G := Measure.pi (fun _ : J => gaussianReal 0 1)
    let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
    let A (m : UpperEntries n) := frozenStableCavityCoefficient i m E η
    let F (x : UpperIndex n → ℝ × ℝ) := cavityDenominator E η (stableDiagonalCavitySum p x i E η)
    (∫ x, (F x)^((-q : ℝ) : ℂ) ∂P) = (Real.Gamma q : ℂ)⁻¹ *
      (∫ m, ∫ g, laplaceMoment (α/2) (q-1) z (stableRowLaplaceInput α (stableScale α) n (A m) g) ∂G ∂Q) ∧
    (∫ x, ((‖F x‖^(-q) : ℝ) : ℂ) ∂P) =
      ∫ m, ∫ g, angularAbsoluteMomentTransform (α/2) q z
        (fun u => stableRowGaussianArgument α (stableScale α) n (fun j => angularPairing (A m j) u) g) ∂G ∂Q := by
  intro J P Q G z A F
  let R := Measure.pi (fun _ : J => scaledStableMarginal α n (law.joint.map Prod.fst))
  let split := stableRowAndRemovalMinor p i
  let D := stableCavitySplitDenominator i E η
  let H (rm : (J → ℝ) × UpperEntries n) := (D rm)^((-q : ℝ) : ℂ)
  let B (rm : (J → ℝ) × UpperEntries n) := (‖D rm‖^(-q) : ℝ)
  let _ : IsProbabilityMeasure (law.joint.map Prod.fst) := law.stable.1
  let _ : IsProbabilityMeasure (scaledStableMarginal α n (law.joint.map Prod.fst)) :=
    isProbabilityMeasure_scaledStableMarginal α n _
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (measurable_zeroSites {i}).aemeasurable).2 inferInstance
  have hMP : MeasurePreserving split P (R.prod Q) := measurePreserving_stableRowAndRemovalMinor p law i
  have hEq (x : UpperIndex n → ℝ × ℝ) : D (split x) = F x :=
    stableRowDenominator_stableRowAndRemovalMinor p x i E η hη
  have hDM : Measurable D := measurable_stableCavitySplitDenominator i E η hη
  have hRe rm : η ≤ (D rm).re := stableCavitySplitDenominator_re_ge i E η hη rm
  have hHI : Integrable H (R.prod Q) := by
    simpa only [H,Complex.ofReal_neg] using integrable_cpow_neg_of_re_ge (R.prod Q) hDM hq.le hη hRe
  have hBI : Integrable (fun rm => (B rm : ℂ)) (R.prod Q) := by
    have hPow : Measurable (fun y : ℝ => y^(-q)) := measurable_rpow_const (-q)
    have hM : Measurable B := hPow.comp hDM.norm
    refine ((integrable_const (η^(-q))).mono' hM.aestronglyMeasurable (ae_of_all _ fun rm => ?_)).ofReal
    unfold B
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow_of_nonpos hη ((hRe rm).trans (Complex.re_le_norm _)) (neg_nonpos.mpr hq.le)
  have hHMap := integral_map (μ := P) hMP.measurable.aemeasurable
    (show AEStronglyMeasurable H (P.map split) from hMP.map_eq.symm ▸ hHI.aestronglyMeasurable)
  have hBMap := integral_map (μ := P) hMP.measurable.aemeasurable
    (show AEStronglyMeasurable (fun rm => (B rm : ℂ)) (P.map split) from hMP.map_eq.symm ▸ hBI.aestronglyMeasurable)
  rw [hMP.map_eq] at hHMap hBMap
  have hHMap' : ∫ rm, H rm ∂R.prod Q = ∫ x, (F x)^((-q : ℝ) : ℂ) ∂P := by simpa only [H,hEq] using hHMap
  have hBMap' : ∫ rm, (B rm : ℂ) ∂R.prod Q = ∫ x, ((‖F x‖^(-q) : ℝ) : ℂ) ∂P := by simpa only [B,hEq] using hBMap
  have hFrozen (m : UpperEntries n) := stableCavity_frozen_transform_identities hα law hn i m E η hη hq
    (u := 1) (by simp) (by simp) (by simp)
  constructor
  · rw [← hHMap',integral_prod_symm _ hHI,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun m => (hFrozen m).2.1
  · rw [← hBMap',integral_prod_symm _ hBI]
    apply integral_congr_ae
    exact ae_of_all _ fun m => (hFrozen m).2.2

end LevyProbe
