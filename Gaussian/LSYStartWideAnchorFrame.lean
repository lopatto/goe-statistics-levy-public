module

public import Gaussian.LSYPhysicalMixedAnchors
public import Gaussian.LSYMixedInterpolationChartData
public import Gaussian.CanonicalMixedObservedAnchors
public import Gaussian.CanonicalMixedCompactPathBounds
public import Gaussian.InterpolationReferenceTransportFamily
public import Gaussian.FiniteAbsRankWindow

/-! Exact wide bulk positions and rates selected from the original starting arrays. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The original continuum-plus-atomic reference selects its full rank paths
and closed-time rates measurably using the observed initial data. Lower
bounds on both rank margins follow from the initial energy margin and
the same Lipschitz chart, so the reference can be used after padding. -/
theorem eventually_lsy_startWideAnchorFrame_of_poles
    {δ l L B₁ B₂ U B κ a q τ K β ω₀ ω₁ : ℝ}
    (hδ : 0 < δ) (hl : 0 < l) (hL : 0 < L) (hB₁ : 0 ≤ B₁) (hU : 0 ≤ U)
    (hB : 0 ≤ B) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (ha : 8*κ ≤ a)
    (hq : 0 < q) (hqa : 4*κ ≤ q*a) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hβ : β < 1/2) (hω₀ : 0 < ω₀) (hω₁ : ω₁ ≤ ω₀/2) :
    let c := min (1/L) (L⁻¹/Real.pi)
    let D := max (1/l) (U/Real.pi)
    let b := (3/4 : ℝ)
    let C := (max (B₁/l^3) (B/(b*Real.pi))/c^3+(D*B/b)/c^2*K)/τ
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
      {z : Ω × Icc (0:ℝ) 1 → Fin n → ℝ} (_hz : Measurable z)
      {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi i₀ : Fin n} (h : lo < hi)
      (_hMiddle : i₀ ∈ Icc lo hi)
      (ψ : ℝ → ℝ → ℝ) (G t₀ T ρ₀ : ℝ)
      (_hG : 0 < G) (hT : 0 < T), τ*(n : ℝ)^(ω₀-1) ≤ t₀ → t₀ ≤ (n : ℝ)^(-δ)*G^2 →
      T ≤ K*(n : ℝ)^(ω₁-1) →
      (∀ α ∈ Icc (0:ℝ) 1, ψ α lo ≤ -(a*G) ∧ a*G ≤ ψ α hi) →
      ∀ (hSmooth : LSYMixedInterpolationChartData lo hi i₀ ψ t₀ l L B₁ B₂ ρ₀),
      let A := Icc (0:ℝ) 1
      let I := Icc (0:ℝ) T
      let R := κ*G
      let W := (n : ℝ)*c*R/8
      let μ (u : Ω × A) := interpolationReferenceMeasure p lo hi (ψ u.2.val) (z u)
      let _hProb (u : Ω × A) : IsProbabilityMeasure (μ u) :=
        isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h
          ((hSmooth.jointContinuous.comp (continuous_const.prodMk continuous_id)).measurable) (z u)
      let rank := fun i : Fin n => ((i : ℝ)+p)/(n : ℝ)
      let γ (u : Ω × A) (t : ℝ) (i : Fin n) := classicalSpectralLocation
        (fun e => (freeSpectralMeasureLaw (μ u) t).real (Iic e)) (rank i)
      let m (u : Ω × A) (t e : ℝ) := freeSpectralMeasureStieltjes (μ u) t (e:ℂ)
      ∃ il iu : Fin n, ∃ hInner : il ≤ iu,
        (∀ i : Fin n, i ∈ Icc il iu ↔ |(i : ℝ)-(i₀ : ℝ)| ≤ W) ∧
        ∃ Γ rates : Ω × A → Fin n → C(I,ℝ), Measurable Γ ∧ Measurable rates ∧
          (∀ u t, Monotone (fun i => Γ u i t)) ∧
          ∀ u : Ω × A, Monotone (z u) →
            (∀ i ∈ Icc lo hi, |z u i-ψ u.2.val i| ≤ (n : ℝ)^(β-1)) →
            (∀ e ∈ Icc (q*ψ u.2.val lo) (q*ψ u.2.val hi),
              ∀ w : ℂ, 0 < w.im → |w.re-e| ≤ Real.sqrt t₀ →
              (spectralMeasureStieltjes (μ u) w).im ≤ U ∧
              ‖∫ y, (spectralCauchyKernel w y)^2 ∂(μ u)‖ ≤ B/t₀) →
            CanonicalMixedBulkWindow (μ u) 0 R T t₀ c D b U B ρ₀ ∧
            (∀ i ∈ Icc il iu,
              (i : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) ∧
              CanonicalMixedInnerAnchorData (μ u) 0 R T (rank i) (ψ u.2.val i)) ∧
            γ u 0 i₀ = 0 ∧
            (∀ t ∈ Icc 0 T, ∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
              |γ u t i-γ u t i₀-(((i : ℝ)-(i₀ : ℝ))/(n : ℝ))/ρ₀| ≤ C/(n : ℝ)) ∧
            (n : ℝ)^(ω₀/2) ≤ W ∧
            ∀ t : I,
              (∀ i : Fin n, Γ u i t = γ u t.val (projIcc il iu hInner i).val ∧
                (0 < t.val → rates u i t = (m u t.val (Γ u i t)).re) ∧
                HasDerivWithinAt (fun s => Γ u i (projIcc 0 T hT.le s))
                  (-(rates u i t)) I t.val) ∧
              ∀ i j : Fin n, HasDerivWithinAt
                (fun s => Γ u j (projIcc 0 T hT.le s)-Γ u i (projIcc 0 T hT.le s))
                (rates u i t-rates u j t) I t.val ∧
                (i ≤ j →
                  let p₀ := rank (projIcc il iu hInner i).val
                  let p₁ := rank (projIcc il iu hInner j).val
                  (p₁-p₀)/D ≤ Γ u j t-Γ u i t ∧ Γ u j t-Γ u i t ≤ (p₁-p₀)/c) ∧
                |rates u j t-rates u i t| ≤ (B/(b*t₀))*|Γ u j t-Γ u i t| := by
  intro c D b C
  have ha₀ : 0 < a := (by positivity : 0 < 8*κ).trans_le ha
  let cut := a/L
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hD : 0 < D := (by positivity : 0 < 1/l).trans_le (le_max_left _ _)
  have hFit : c*κ/8 < cut := by
    have hCL : c*L ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right (min_le_left (1/L) (L⁻¹/Real.pi)) hL.le).trans_eq ?_
      field_simp
    unfold cut
    apply (lt_div_iff₀ hL).2
    have h := mul_le_mul_of_nonneg_right hCL (show 0 ≤ κ/8 by positivity)
    linarith only [show c*κ/8*L = c*L*(κ/8) by ring,h,ha,hκ]
  filter_upwards [eventually_lsy_physical_mixed_anchors_with_asymmetricWideWindow
    (B₂:=B₂) hδ hl hL hB₁ hU hB hκ hκ₁ ha hq hqa (show 0 < cut by positivity)
    hτ hK hβ hω₀ hω₁] with n hPhysical
  intro Ω _ z hz p hp₀ hp₁ lo hi i₀ h hMiddle ψ G t₀ T ρ₀ hG hT hBase hSource hShort
    hEnds hSmooth A I R W μ hProb rank γ m
  let N := (n:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i₀.isLt)
  have hR : 0 < R := mul_pos hκ hG
  have hCut : cut*N*G ≤ min ((i₀:ℝ)-(lo:ℝ)) ((hi:ℝ)-(i₀:ℝ)) := by
    let hα : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
    have hLm : (lo:ℝ) ≤ (i₀:ℝ) := by exact_mod_cast hMiddle.1
    have hUm : (i₀:ℝ) ≤ (hi:ℝ) := by exact_mod_cast hMiddle.2
    have hLH : (lo:ℝ) ≤ (hi:ℝ) := hLm.trans hUm
    obtain ⟨hLeft,hRight⟩ := hEnds 0 hα
    have hCenter := (hSmooth.center 0 hα).1
    have hLip := (hSmooth.chart 0 hα).2.1
    have hLower := hLip i₀ ⟨hLm,hUm⟩ lo ⟨le_rfl,hLH⟩
    have hUpper := hLip hi ⟨hLH,le_rfl⟩ i₀ ⟨hLm,hUm⟩
    rw [hCenter,zero_sub,abs_neg,abs_of_nonpos (by linarith only [hLeft,mul_pos ha₀ hG]),
      abs_of_nonneg (sub_nonneg.mpr hLm)] at hLower
    rw [hCenter,sub_zero,abs_of_nonneg (by linarith only [hRight,mul_pos ha₀ hG]),
      abs_of_nonneg (sub_nonneg.mpr hUm)] at hUpper
    have hscale (D : ℝ) (hD : a*G ≤ (L/N)*D) : cut*N*G ≤ D := by
      have hm := mul_le_mul_of_nonneg_left hD (show 0 ≤ N/L by positivity)
      have he : N/L*(L/N*D) = D := by field_simp
      rw [he] at hm
      exact (show cut*N*G = N/L*(a*G) by unfold cut; ring).le.trans hm
    exact le_min (hscale _ (by linarith only [hLeft,hLower]))
      (hscale _ (hRight.trans hUpper))
  have hRank : Monotone rank := by
    intro i j hij
    have hCast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right (by linarith only [hCast]) hN.le
  obtain ⟨il,iu,hiL,hiU,hBand⟩ := exists_fin_Icc_eq_abs_rank_window i₀
    (show 0 ≤ W from div_nonneg (mul_nonneg (mul_nonneg hN.le hc.le) hR.le) (by norm_num))
  let hInner := hiL.trans hiU
  let φ (v : (Ω × A) × ℝ) := ψ v.1.2.val v.2
  have hα : Measurable (fun u : Ω × A => u.2.val) := measurable_subtype_coe.comp measurable_snd
  have hφ : Measurable φ :=
    hSmooth.jointContinuous.measurable.comp ((hα.comp measurable_fst).prodMk measurable_snd)
  let ν := interpolationBaseLabelMeasure p lo hi
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_interpolationBaseLabelMeasure hp₀ hp₁ h
  let ψMap (v : (Ω × A) × ℝ) := interpolationExtendedPath lo hi (ψ v.1.2.val) (z v.1) v.2
  have hΨ : Measurable ψMap := measurable_interpolationExtendedPath_family lo hi hφ hz
  have hRow (u : Ω × A) : Continuous (ψ u.2.val) :=
    hSmooth.jointContinuous.comp (continuous_const.prodMk continuous_id)
  have hMap (u : Ω × A) : ν.map (fun x => ψMap (u,x)) = μ u :=
    map_interpolationBaseLabelMeasure hp₀ hp₁ h.le (hRow u).measurable (z u)
  obtain ⟨Γ,rates,hΓ,hRates,hOrd,hExact⟩ := exists_measurable_canonicalMixedAnchors_of_observations
    (E:=0) (t₀:=t₀) (V:=U) (B:=B) (b:=b) (ρ₀:=ρ₀)
    ν hΨ hInner hT hR hc hD rank hRank (fun u i => ψ u.2.val i)
  refine ⟨il,iu,hInner,hBand,Γ,rates,hΓ,hRates,hOrd,?_⟩
  intro u hMono hRigid hPole
  obtain ⟨hBulk,_,hZero,hGrid,_,hWide,hAnchors⟩ := hPhysical p hp₀ hp₁ lo hi i₀ h
    (ψ u.2.val) (hRow u) (z u) G t₀ T ρ₀ hG hT hBase hSource hShort hCut
    (hEnds u.2.val u.2.property).1 (hEnds u.2.val u.2.property).2
    (hSmooth.center u.2.val u.2.property).1 (hSmooth.center u.2.val u.2.property).2.deriv
    hMono hRigid (hSmooth.chart u.2.val u.2.property).1 (hSmooth.chart u.2.val u.2.property).2.1
    (hSmooth.chart u.2.val u.2.property).2.2 hPole
  have hInner' (i : Fin n) (hi : i ∈ Icc il iu) :=
    hAnchors hFit i ((hBand i).mp hi)
  have hPaths (i : Fin n) (t : I) :=
    hExact u (by simpa only [hMap u] using hBulk)
      (fun j hj => by simpa only [hMap u] using (hInner' j hj).2) i t
  have hCanonical : ∀ i : Fin n, ∀ t : I,
      Γ u i t = γ u t.val (projIcc il iu hInner i).val ∧
      (0 < t.val → rates u i t = (m u t.val (Γ u i t)).re) ∧
      HasDerivWithinAt (fun s => Γ u i (projIcc 0 T hT.le s)) (-(rates u i t)) I t.val := by
    intro i t
    simpa only [γ,m,hMap u] using hPaths i t
  have hPair := canonicalMixedCompactPaths_pair_bounds hInner (μ u) hT hR hc hD
    (by norm_num : 0 < b) hBulk hRank (fun i hi => (hInner' i hi).2) (Γ u) (rates u) hCanonical
  exact ⟨hBulk,hInner',hZero,hGrid,hWide,fun t => ⟨fun i => hCanonical i t,fun i j => hPair i j t⟩⟩

end LevyProbe
