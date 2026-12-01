module

public import Gaussian.CanonicalMixedCenterLabelDerivative
public import Gaussian.InterpolationCenterWeightedPoles

/-! The same affine continuous-plus-atomic reference supplies the full label derivative. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped unitInterval

namespace LevyProbe

/-- The pole interval stays inside the smooth chart and excludes all exterior
labels, using ordered matched endpoints and the original bulk margin. -/
theorem interpolation_centerPoleCore_of_symmetric_margin
    {n : ℕ} {lo hi : Fin n} {ψ : ℝ → ℝ} {z : Fin n → ℝ}
    (hMono : Monotone z) {w : ℂ} {t₀ e₀ aG : ℝ}
    (hEnds : ψ lo ≤ -aG ∧ aG ≤ ψ hi)
    (hL : |z lo-ψ lo| ≤ e₀) (hR : |z hi-ψ hi| ≤ e₀)
    (hMargin : |w.re|+t₀+e₀ < aG) :
    Icc (w.re-t₀) (w.re+t₀) ⊆ Ioo (ψ lo) (ψ hi) ∧
      ∀ i : Fin n, i ∉ Icc lo hi → z i ∉ Icc (w.re-t₀) (w.re+t₀) := by
  have he₀ : 0 ≤ e₀ := (abs_nonneg _).trans hL
  have hW := abs_le.mp (le_refl |w.re|)
  refine ⟨fun x hx => ⟨?_,?_⟩,?_⟩
  · linarith only [hx.1,hEnds.1,hW.1,hMargin,he₀]
  · linarith only [hx.2,hEnds.2,hW.2,hMargin,he₀]
  intro i hi' hIn
  by_cases hil : i < lo
  · have hOrd := hMono hil.le
    linarith only [hOrd,hEnds.1,(abs_le.mp hL).2,hW.1,hMargin,hIn.1]
  · have hih : hi < i := lt_of_not_ge (fun hle => hi' ⟨le_of_not_gt hil,hle⟩)
    have hOrd := hMono hih.le
    linarith only [hOrd,hEnds.2,(abs_le.mp hR).1,hW.2,hMargin,hIn.2]

set_option maxHeartbeats 400000 in
/-- With the exact affine chart and its canonical rank, the actual observed
compact drift has a joint-continuous label derivative for all positive times.
The uniform bound has the source initial-smoothing scale. -/
theorem exists_interpolation_centerRate_labelDerivative
    {l L B₁ B₂ c b U B : ℝ} (hl : 0 < l) (hc : 0 < c) (hb : 0 < b)
    (hU : 0 ≤ U) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi i₀ : Fin n} (h : lo < hi)
      {X Y : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y) (v d : Fin n → ℝ)
      {t₀ T R e₀ aG ρ₀ D rank V : ℝ}
      (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ 1) (hT : 0 < T) (hR : 0 < R) (hV : 1 ≤ V)
      (hMargin : 2*R+Real.sqrt T+t₀+e₀ < aG),
      let Time := Icc (0:ℝ) T
      let ψ := fun a => affineSpectralPosition Y (fun x => X x-Y x) a
      let z := fun a => affineSpectralPosition v d a
      let ν := fun a => interpolationReferenceMeasure p lo hi (ψ a) (z a)
      let _hProb (a : ℝ) : IsProbabilityMeasure (ν a) :=
        isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h
          (measurable_affineSpectralPosition hY.measurable (hX.sub hY).measurable a) (z a)
      let γ := fun a t => classicalSpectralLocation
        (fun e => (freeSpectralMeasureLaw (ν a) t).real (Iic e)) rank
      let M := fun (a t e : ℝ) => freeSpectralMeasureStieltjes (ν a) t (e:ℂ)
      LSYMixedInterpolationChartData lo hi i₀ ψ t₀ l L B₁ B₂ ρ₀ →
      (∀ a ∈ Icc (0:ℝ) 1, ψ a lo ≤ -aG ∧ aG ≤ ψ a hi ∧ Monotone (z a) ∧
        |z a lo-ψ a lo| ≤ e₀ ∧ |z a hi-ψ a hi| ≤ e₀) →
      (∀ x ∈ Icc (lo:ℝ) (hi:ℝ), |X x-Y x| ≤ V) → (∀ i, |d i| ≤ V) →
      (∀ a ∈ Icc (0:ℝ) 1, CanonicalMixedBulkWindow (ν a) 0 R T t₀ c D b U B ρ₀) →
      (∀ a ∈ Icc (0:ℝ) 1, (ν a).real (Iic 0) = rank) →
      ∀ rate : I → C(Time,ℝ),
      (∀ a : I, ∀ t : Time, 0 < t.val → rate a t = (M a.val t.val (γ a.val t.val)).re) →
      ∃ slope : I → ℝ → ℝ,
        Continuous (fun x : I × Ioc (0:ℝ) T => slope x.1 x.2.val) ∧
        (∀ a : I, ∀ t : Time, 0 < t.val →
          HasDerivWithinAt (fun b : ℝ => rate (projIcc 0 1 zero_le_one b) t)
            (slope a t.val) (Icc 0 1) a.val) ∧
        ∀ a : I, ∀ t ∈ Ioc (0:ℝ) T, |slope a t| ≤ K*V/t₀ := by
  obtain ⟨Pχ,hPχ,hPole⟩ := exists_interpolation_center_weightedPole_bound (L := L)
    (B₁ := B₁) (B₂ := B₂) hl hU
  refine ⟨(B+Pχ)/b,div_nonneg (add_nonneg hB hPχ) hb.le,?_⟩
  intro n p hp₀ hp₁ lo hi i₀ h X Y hX hY v d t₀ T R e₀ aG ρ₀ D rank V
    ht₀ ht₁ hT hR hV hMargin Time ψ z ν hProb γ M hChart hBounds hVChart hVParticle
    hBulk hRank rate hRate
  let μ := interpolationBaseLabelMeasure p lo hi
  let s := fun x => X x-Y x
  let base := interpolationExtendedPath lo hi Y v
  let speed := interpolationExtendedPath lo hi s d
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationBaseLabelMeasure hp₀ hp₁ h
  have hBase : Measurable base := measurable_interpolationExtendedPath lo hi hY.measurable v
  have hSpeed : Measurable speed := measurable_interpolationExtendedPath lo hi (hX.sub hY).measurable d
  have hV₀ : 0 ≤ V := zero_le_one.trans hV
  have hWeight : ∀ᵐ x ∂μ, |speed x| ≤ V :=
    ae_of_all _ (abs_interpolationExtendedPath_le lo hi s d hV₀ hVChart hVParticle)
  have hMap (a : ℝ) (_ha : a ∈ Icc (0:ℝ) 1) : ν a = μ.map (affineSpectralPosition base speed a) :=
    interpolationReferenceMeasure_eq_map_affine hp₀ hp₁ h.le hY.measurable (hX.sub hY).measurable v d a
  have hWeighted (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (w : ℂ) (hw : 0 < w.im)
      (hwE : |w.re-(0:ℝ)| ≤ 2*R+Real.sqrt T) :
      ‖∫ x, (speed x:ℂ)*(affineSpectralKernel base speed a w x)^2 ∂μ‖ ≤ Pχ*V/t₀ := by
    obtain ⟨hLo,hHi,hMono,hLe,hRe⟩ := hBounds a ha
    have hSmall : |w.re|+t₀+e₀ < aG := by
      rw [sub_zero] at hwE
      linarith only [hwE,hMargin]
    obtain ⟨hCore,hOuter⟩ := interpolation_centerPoleCore_of_symmetric_margin hMono
      ⟨hLo,hHi⟩ hLe hRe hSmall
    have hPo := ((hBulk a ha).initialPole ⟨w.re,t₀⟩ ht₀ hwE).1
    have hVChart' : ∀ x ∈ Icc (lo:ℝ) (hi:ℝ), |ψ 1 x-ψ 0 x| ≤ V := by
      intro x hx
      simpa [ψ,affineSpectralPosition] using hVChart x hx
    have hP := hPole hp₀ hp₁ h ht₀ ht₁ hChart d hV hVChart' hVParticle
      a ha (z a) w hw hCore hOuter hPo
    have hS : (fun x => ψ 1 x-ψ 0 x) = s := by
      funext x
      simp [ψ,s,affineSpectralPosition]
    change ‖∫ x, ((interpolationExtendedPath lo hi (fun x => ψ 1 x-ψ 0 x) d x):ℂ)*
      (spectralCauchyKernel w (interpolationExtendedPath lo hi (ψ a) (z a) x))^2 ∂μ‖ ≤ _ at hP
    rw [hS] at hP
    simpa only [affineSpectralKernel, affineSpectralPosition_interpolationExtendedPath,base,speed]
      using hP
  obtain ⟨hC,hDer,hBound⟩ := exists_canonicalMixed_center_label_derivative μ hBase hSpeed hV₀ hWeight
    ν hMap hR hc hb hBulk hRank hWeighted
  let slope := fun (a : I) t => affineSpectralCenterRateSlope μ base speed a.val t (γ a.val t) (M a.val t (γ a.val t))
  refine ⟨slope,hC,?_,?_⟩
  · intro a t ht
    have ht' : t.val ∈ Ioc (0:ℝ) T := ⟨ht,t.property.2⟩
    have hRaw := hDer a.val a.property t.val ht'
    have hEq (b : ℝ) (hM : b ∈ Icc (0:ℝ) 1) :
        rate (projIcc 0 1 zero_le_one b) t = (M b t.val (γ b t.val)).re := by
      simpa only [congrArg Subtype.val (projIcc_of_mem zero_le_one hM)] using
        hRate (projIcc 0 1 zero_le_one b) t ht
    exact hRaw.congr hEq (hEq a.val a.property)
  · intro a t ht
    exact (hBound a.val a.property t ht).trans_eq (by ring)

end LevyProbe
