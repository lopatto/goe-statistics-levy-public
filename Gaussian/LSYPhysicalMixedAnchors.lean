module

public import Gaussian.ActualInterpolationClassicalGrid
public import Gaussian.LSYMixedInitialCutoffGeometry

/-! The original mixed pole estimates give the actual signed grid and reference anchors. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The pole corridor on the original centered interpolation supplies the
short-time comparison grid and the exact closed-time anchors, on the
same good starting event. Every label of the short comparison power is
strictly inside the original cutoff. -/
theorem eventually_lsy_physical_mixed_anchors_with_asymmetricWideWindow
    {δ l L B₁ B₂ U P κ a q cut τ K β ω₀ ω₁ : ℝ}
    (hδ : 0 < δ) (hl : 0 < l) (hL : 0 < L) (hB₁ : 0 ≤ B₁) (hU : 0 ≤ U)
    (hP : 0 ≤ P) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (ha : 8*κ ≤ a)
    (hq : 0 < q) (hqa : 4*κ ≤ q*a) (hCut : 0 < cut) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hβ : β < 1/2) (hω₀ : 0 < ω₀) (hω₁ : ω₁ ≤ ω₀/2) :
    let c := min (1/L) (L⁻¹/Real.pi)
    let D := max (1/l) (U/Real.pi)
    let b := (3/4 : ℝ)
    let C := (max (B₁/l^3) (P/(b*Real.pi))/c^3+(D*P/b)/c^2*K)/τ
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
      (lo hi i₀ : Fin n) (h : lo < hi),
      ∀ (ψ : ℝ → ℝ) (hψ : Continuous ψ) (x : Fin n → ℝ) (G t₀ T ρ₀ : ℝ),
      0 < G → 0 < T → τ*(n : ℝ)^(ω₀-1) ≤ t₀ → t₀ ≤ (n : ℝ)^(-δ)*G^2 →
      T ≤ K*(n : ℝ)^(ω₁-1) → cut*(n : ℝ)*G ≤ min ((i₀:ℝ)-(lo:ℝ)) ((hi:ℝ)-(i₀:ℝ)) →
      ψ lo ≤ -(a*G) → a*G ≤ ψ hi →
      ψ i₀ = 0 → deriv ψ i₀ = ((n : ℝ)*ρ₀)⁻¹ →
      Monotone x → (∀ i ∈ Icc lo hi, |x i-ψ i| ≤ (n : ℝ)^(β-1)) →
      StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)) →
      (∀ u ∈ Icc (lo : ℝ) (hi : ℝ), ∀ v ∈ Icc (lo : ℝ) (hi : ℝ),
        |ψ u-ψ v| ≤ (L/(n : ℝ))*|u-v|) →
      (∀ u ∈ Ioo (lo : ℝ) (hi : ℝ), DifferentiableAt ℝ ψ u ∧
        DifferentiableAt ℝ (deriv ψ) u ∧ DifferentiableAt ℝ (deriv (deriv ψ)) u ∧
        deriv ψ u ∈ Icc (l/(n : ℝ)) (L/(n : ℝ)) ∧
        |deriv (deriv ψ) u| ≤ B₁/((n : ℝ)^2*t₀) ∧
        |deriv (deriv (deriv ψ)) u| ≤ B₂/((n : ℝ)^3*t₀^2)) →
      let R := κ*G
      let μ := interpolationReferenceMeasure p lo hi ψ x
      letI : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hψ.measurable x
      let F := fun t e => (freeSpectralMeasureLaw μ t).real (Iic e)
      let γ := fun (t : ℝ) (i : Fin n) => classicalSpectralLocation (F t) (((i : ℝ)+p)/(n : ℝ))
      (∀ e ∈ Icc (q*ψ lo) (q*ψ hi), ∀ w : ℂ, 0 < w.im → |w.re-e| ≤ Real.sqrt t₀ →
        (spectralMeasureStieltjes μ w).im ≤ U ∧ ‖∫ y, (spectralCauchyKernel w y)^2 ∂μ‖ ≤ P/t₀) →
      CanonicalMixedBulkWindow μ 0 R T t₀ c D b U P ρ₀ ∧
      (∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
        (i : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) ∧
        CanonicalMixedInnerAnchorData μ 0 R T (((i : ℝ)+p)/(n : ℝ)) (ψ i)) ∧
      γ 0 i₀ = 0 ∧
      (∀ t ∈ Icc 0 T, ∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
        |γ t i-γ t i₀-(((i : ℝ)-(i₀ : ℝ))/(n : ℝ))/ρ₀| ≤ C/(n : ℝ)) ∧
      (∀ t ∈ Icc 0 T, ∀ i j : Fin n,
        |(i : ℝ)-(i₀ : ℝ)|+|(j : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
        |γ t j-γ t i-(((j : ℝ)-(i : ℝ))/(n : ℝ))/ρ₀| ≤ (2*C)/(n : ℝ)) ∧
      (n : ℝ)^(ω₀/2) ≤ (n : ℝ)*c*R/8 ∧
      (c*κ/8 < cut → ∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)*c*R/8 →
        (i : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) ∧
        CanonicalMixedInnerAnchorData μ 0 R T (((i : ℝ)+p)/(n : ℝ)) (ψ i)) := by
  intro c D b C
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hD : 0 ≤ D := (div_nonneg hU Real.pi_pos.le).trans (le_max_right _ _)
  have hβscale : 2*β < ω₀+1 := by linarith only [hβ,hω₀]
  have hδt := eventually_lsy_mixed_fractional_radius (A := 1) (κ := κ) (τ := τ) hδ hτ hκ
    zero_le_one hβscale
  have hTbound := eventually_lsy_mixed_grid_scale_budgets hτ hK hc hD hP (hω₁.trans_lt (half_lt_self hω₀))
  have hRankInner := eventually_lsy_classical_grid_lt_bulk_mass (ω₀ := ω₀) hτ
    (by positivity : 0 < 1/L) (by norm_num : 0 < (1/4 : ℝ))
  have hRankCut := eventually_lsy_classical_grid_lt_bulk_mass (ω₀ := ω₀) hτ hCut zero_lt_one
  have hRankWide := eventually_lsy_classical_grid_lt_bulk_mass (ω₀ := ω₀) hτ hc (by norm_num : 0 < (1/8:ℝ))
  filter_upwards [hδt,hTbound,hRankInner,hRankCut,hRankWide] with n hδt hTbound hRankInner hRankCut hRankWide
  intro p hp₀ hp₁ lo hi i₀ h ψ hψ x G t₀ T ρ₀ hG hT hBase hSource hShort hCnt
    hLeft hRight hCenter hMatch hMono hRigid hStrict hLip hDer R μ F γ hPole
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hψ.measurable x
  let N := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i₀.isLt)
  have hR : 0 < R := mul_pos hκ hG
  have hRG : R ≤ G := mul_le_of_le_one_left hG.le hκ₁
  have h8 : 8*R ≤ a*G := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_right ha hG.le]
  have h4 : 4*R ≤ q*(a*G) := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_right hqa hG.le]
  let width := min ((i₀:ℝ)-(lo:ℝ)) ((hi:ℝ)-(i₀:ℝ))
  have hk : 0 < width := (mul_pos (mul_pos hCut hN) hG).trans_le hCnt
  have hi₀ : (i₀ : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) := by
    exact ⟨sub_pos.mp (hk.trans_le (min_le_left _ _)),sub_pos.mp (hk.trans_le (min_le_right _ _))⟩
  obtain ⟨htR,hErr⟩ := hδt G t₀ hG hBase hSource
  have hErr : N^(β-1) ≤ R := by simpa only [one_mul] using hErr
  obtain ⟨hTroot,hTime,hRank,hStable⟩ := hTbound R t₀ T hR hBase htR hT.le hShort
  have hGsq : t₀ ≤ G^2 := htR.trans (pow_le_pow_left₀ hR.le hRG 2)
  have hRankInside : N^(ω₀/2-1) < (1/L)*(R/4) := by
    simpa only [show (1/4:ℝ)*R=R/4 by ring] using hRankInner R t₀ hR hBase htR
  have hRankCut' : N^(ω₀/2-1) < cut*G := by
    simpa only [one_mul] using hRankCut G t₀ hG hBase hGsq
  have hExtL (i : Fin n) (hi : i < lo) : x i < 0-R := by
    have hLo := (abs_le.mp (hRigid lo ⟨le_rfl,h.le⟩)).2
    linarith only [hMono hi.le,hLo,hLeft,h8,hErr,hR]
  have hExtR (i : Fin n) (hi : hi < i) : 0+R < x i := by
    have hHi := (abs_le.mp (hRigid _ ⟨h.le,le_rfl⟩)).1
    linarith only [hMono hi.le,hHi,hRight,h8,hErr,hR]
  have hMargin (e : ℝ) (he : e ∈ Ioo ((0:ℝ)-2*R) (0+2*R)) :
      ψ lo+Real.sqrt T+R ≤ e ∧ e+Real.sqrt T+R ≤ ψ hi :=
    ⟨by linarith only [he.1,hLeft,h8,hTroot,hR],by linarith only [he.2,hRight,h8,hTroot,hR]⟩
  have hPole' (w : ℂ) (hw : 0 < w.im) (hwR : |w.re-(0:ℝ)| ≤ 2*R+Real.sqrt T) :
      (spectralMeasureStieltjes μ w).im ≤ U ∧ ‖∫ y, (spectralCauchyKernel w y)^2 ∂μ‖ ≤ P/t₀ := by
    have hW := abs_le.mp hwR
    have hLo := mul_le_mul_of_nonneg_left hLeft hq.le
    have hHi := mul_le_mul_of_nonneg_left hRight hq.le
    have he : w.re ∈ Icc (q*ψ lo) (q*ψ hi) :=
      ⟨by nlinarith only [hW.1,hLo,h4,hTroot,hR],by nlinarith only [hW.2,hHi,h4,hTroot,hR]⟩
    exact hPole w.re he w hw (by rw [sub_self,abs_zero]; exact Real.sqrt_nonneg t₀)
  obtain ⟨hZero,hGrid,hGaps,hBulk,_,hAnchors⟩ := interpolationReference_classical_grid_and_bulk hp₀ hp₁ h hi₀
    hψ.measurable hψ.continuousOn hStrict x hR hT hl hL hL hB₁ hP hK hτ hBase hω₁ hShort
    (hTroot.trans (by linarith only [hR])) hStable hDer hLip hCenter hMatch hExtL hExtR hMargin
    hTime hRank hPole'
  have hAdmissible (i : Fin n) (hCutDist : |(i : ℝ)-(i₀ : ℝ)| < width)
      (hEnergy : (L/N)*|(i : ℝ)-(i₀ : ℝ)| ≤ R/4) :
      (i : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) ∧
      CanonicalMixedInnerAnchorData μ 0 R T (((i : ℝ)+p)/(n : ℝ)) (ψ i) := by
    have hIn : (i : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) := by
      have hl := (abs_lt.mp hCutDist).1
      have hr := (abs_lt.mp hCutDist).2
      have hL : width ≤ (i₀:ℝ)-(lo:ℝ) := min_le_left _ _
      have hR : width ≤ (hi:ℝ)-(i₀:ℝ) := min_le_right _ _
      exact ⟨by linarith only [hl,hL],by linarith only [hr,hR]⟩
    have hNear := hLip i (Ioo_subset_Icc_self hIn) i₀ (Ioo_subset_Icc_self hi₀)
    rw [hCenter] at hNear
    exact ⟨hIn,hAnchors i hIn (hNear.trans hEnergy)⟩
  have hWide : N^(ω₀/2) ≤ N*c*R/8 := by
    have h := hRankWide R t₀ hR hBase htR
    rw [Real.rpow_sub hN,Real.rpow_one] at h
    exact ((div_lt_iff₀ hN).mp h).le.trans_eq (by ring)
  refine ⟨hBulk,?_,hZero,fun t ht i hi => (hGrid t ht i hi).2.2,hGaps,hWide,?_⟩
  · intro i hWithin
    have hDist : |(i : ℝ)-(i₀ : ℝ)|/N ≤ N^(ω₀/2-1) := by
      rw [Real.rpow_sub hN,Real.rpow_one]
      exact div_le_div_of_nonneg_right hWithin hN.le
    have hCutDist : |(i : ℝ)-(i₀ : ℝ)| < width := by
      have h := mul_lt_mul_of_pos_right (hDist.trans_lt hRankCut') hN
      rw [div_mul_cancel₀ _ hN.ne'] at h
      exact h.trans_le ((show cut*G*N=cut*N*G by ring).trans_le hCnt)
    have hEq : (L/N)*|(i : ℝ)-(i₀ : ℝ)| = L*(|(i : ℝ)-(i₀ : ℝ)|/N) := by ring
    have hScale : L*((1/L)*(R/4)) = R/4 := by field_simp [hL.ne']
    exact hAdmissible i hCutDist (hEq.trans_le
      ((mul_le_mul_of_nonneg_left (hDist.trans_lt hRankInside).le hL.le).trans_eq hScale))
  · intro hFit i hWithin
    have hCutDist : |(i : ℝ)-(i₀ : ℝ)| < width := by
      refine hWithin.trans_lt ?_
      have hLt := mul_lt_mul_of_pos_right hFit (mul_pos hN hG)
      have hEq₁ : (c*κ/8)*(N*G) = N*c*R/8 := by unfold R; ring
      have hEq₂ : cut*(N*G) = cut*N*G := by ring
      rw [hEq₁,hEq₂] at hLt
      exact hLt.trans_le hCnt
    apply hAdmissible i hCutDist
    have hCL : L*c ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (min_le_left (1/L) (L⁻¹/Real.pi)) hL.le
      exact this.trans_eq (by field_simp [hL.ne'])
    calc
      (L/N)*|(i : ℝ)-(i₀ : ℝ)| ≤ (L/N)*(N*c*R/8) := mul_le_mul_of_nonneg_left hWithin (by positivity)
      _ = (L*c)*(R/8) := by field_simp [hN.ne']
      _ ≤ R/8 := mul_le_of_le_one_left (by positivity) hCL
      _ ≤ R/4 := by linarith only [hR]

/-- The symmetric chart is a special case with its two rank margins equal. -/
theorem eventually_lsy_physical_mixed_anchors_with_wideWindow
    {δ l L B₁ B₂ U P κ a q cut τ K β ω₀ ω₁ : ℝ}
    (hδ : 0 < δ) (hl : 0 < l) (hL : 0 < L) (hB₁ : 0 ≤ B₁) (hU : 0 ≤ U)
    (hP : 0 ≤ P) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (ha : 8*κ ≤ a)
    (hq : 0 < q) (hqa : 4*κ ≤ q*a) (hCut : 0 < cut) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hβ : β < 1/2) (hω₀ : 0 < ω₀) (hω₁ : ω₁ ≤ ω₀/2) :
    let c := min (1/L) (L⁻¹/Real.pi)
    let D := max (1/l) (U/Real.pi)
    let b := (3/4 : ℝ)
    let C := (max (B₁/l^3) (P/(b*Real.pi))/c^3+(D*P/b)/c^2*K)/τ
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
      (lo hi i₀ : Fin n) (h : lo < hi) (k : ℕ),
      (lo : ℝ) = (i₀ : ℝ)-(k : ℝ) → (hi : ℝ) = (i₀ : ℝ)+(k : ℝ) →
      ∀ (ψ : ℝ → ℝ) (hψ : Continuous ψ) (x : Fin n → ℝ) (G t₀ T ρ₀ : ℝ),
      0 < G → 0 < T → τ*(n : ℝ)^(ω₀-1) ≤ t₀ → t₀ ≤ (n : ℝ)^(-δ)*G^2 →
      T ≤ K*(n : ℝ)^(ω₁-1) → cut*(n : ℝ)*G ≤ (k : ℝ) →
      ψ lo ≤ -(a*G) → a*G ≤ ψ hi →
      ψ i₀ = 0 → deriv ψ i₀ = ((n : ℝ)*ρ₀)⁻¹ →
      Monotone x → (∀ i ∈ Icc lo hi, |x i-ψ i| ≤ (n : ℝ)^(β-1)) →
      StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)) →
      (∀ u ∈ Icc (lo : ℝ) (hi : ℝ), ∀ v ∈ Icc (lo : ℝ) (hi : ℝ),
        |ψ u-ψ v| ≤ (L/(n : ℝ))*|u-v|) →
      (∀ u ∈ Ioo (lo : ℝ) (hi : ℝ), DifferentiableAt ℝ ψ u ∧
        DifferentiableAt ℝ (deriv ψ) u ∧ DifferentiableAt ℝ (deriv (deriv ψ)) u ∧
        deriv ψ u ∈ Icc (l/(n : ℝ)) (L/(n : ℝ)) ∧
        |deriv (deriv ψ) u| ≤ B₁/((n : ℝ)^2*t₀) ∧
        |deriv (deriv (deriv ψ)) u| ≤ B₂/((n : ℝ)^3*t₀^2)) →
      let R := κ*G
      let μ := interpolationReferenceMeasure p lo hi ψ x
      letI : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hψ.measurable x
      let F := fun t e => (freeSpectralMeasureLaw μ t).real (Iic e)
      let γ := fun (t : ℝ) (i : Fin n) => classicalSpectralLocation (F t) (((i : ℝ)+p)/(n : ℝ))
      (∀ e ∈ Icc (q*ψ lo) (q*ψ hi), ∀ w : ℂ, 0 < w.im → |w.re-e| ≤ Real.sqrt t₀ →
        (spectralMeasureStieltjes μ w).im ≤ U ∧ ‖∫ y, (spectralCauchyKernel w y)^2 ∂μ‖ ≤ P/t₀) →
      CanonicalMixedBulkWindow μ 0 R T t₀ c D b U P ρ₀ ∧
      (∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
        (i : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) ∧
        CanonicalMixedInnerAnchorData μ 0 R T (((i : ℝ)+p)/(n : ℝ)) (ψ i)) ∧
      γ 0 i₀ = 0 ∧
      (∀ t ∈ Icc 0 T, ∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
        |γ t i-γ t i₀-(((i : ℝ)-(i₀ : ℝ))/(n : ℝ))/ρ₀| ≤ C/(n : ℝ)) ∧
      (∀ t ∈ Icc 0 T, ∀ i j : Fin n,
        |(i : ℝ)-(i₀ : ℝ)|+|(j : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
        |γ t j-γ t i-(((j : ℝ)-(i : ℝ))/(n : ℝ))/ρ₀| ≤ (2*C)/(n : ℝ)) ∧
      (n : ℝ)^(ω₀/2) ≤ (n : ℝ)*c*R/8 ∧
      (c*κ/8 < cut → ∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)*c*R/8 →
        (i : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) ∧
        CanonicalMixedInnerAnchorData μ 0 R T (((i : ℝ)+p)/(n : ℝ)) (ψ i)) := by
  intro c D b C
  filter_upwards [eventually_lsy_physical_mixed_anchors_with_asymmetricWideWindow (B₂:=B₂)
    hδ hl hL hB₁ hU hP hκ hκ₁ ha hq hqa hCut hτ hK hβ hω₀ hω₁] with n hn
  intro p hp₀ hp₁ lo hi i₀ h k hLower hUpper ψ hψ x G t₀ T ρ₀ hG hT hBase hSource hShort hCnt
  have hWidth : min ((i₀:ℝ)-(lo:ℝ)) ((hi:ℝ)-(i₀:ℝ)) = (k:ℝ) := by
    have h₁ : (i₀:ℝ)-(lo:ℝ)=(k:ℝ) := by rw [hLower]; ring
    have h₂ : (hi:ℝ)-(i₀:ℝ)=(k:ℝ) := by rw [hUpper]; ring
    rw [h₁,h₂,min_self]
  exact hn p hp₀ hp₁ lo hi i₀ h ψ hψ x G t₀ T ρ₀ hG hT hBase hSource hShort (hWidth.symm ▸ hCnt)

/-- The original narrow signed grid and its closed-time comparison anchors. -/
theorem eventually_lsy_physical_mixed_anchors
    {δ l L B₁ B₂ U P κ a q cut τ K β ω₀ ω₁ : ℝ}
    (hδ : 0 < δ) (hl : 0 < l) (hL : 0 < L) (hB₁ : 0 ≤ B₁) (hU : 0 ≤ U)
    (hP : 0 ≤ P) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (ha : 8*κ ≤ a)
    (hq : 0 < q) (hqa : 4*κ ≤ q*a) (hCut : 0 < cut) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hβ : β < 1/2) (hω₀ : 0 < ω₀) (hω₁ : ω₁ ≤ ω₀/2) :
    let c := min (1/L) (L⁻¹/Real.pi)
    let D := max (1/l) (U/Real.pi)
    let b := (3/4 : ℝ)
    let C := (max (B₁/l^3) (P/(b*Real.pi))/c^3+(D*P/b)/c^2*K)/τ
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
      (lo hi i₀ : Fin n) (h : lo < hi) (k : ℕ),
      (lo : ℝ) = (i₀ : ℝ)-(k : ℝ) → (hi : ℝ) = (i₀ : ℝ)+(k : ℝ) →
      ∀ (ψ : ℝ → ℝ) (hψ : Continuous ψ) (x : Fin n → ℝ) (G t₀ T ρ₀ : ℝ),
      0 < G → 0 < T → τ*(n : ℝ)^(ω₀-1) ≤ t₀ → t₀ ≤ (n : ℝ)^(-δ)*G^2 →
      T ≤ K*(n : ℝ)^(ω₁-1) → cut*(n : ℝ)*G ≤ (k : ℝ) →
      ψ lo ≤ -(a*G) → a*G ≤ ψ hi →
      ψ i₀ = 0 → deriv ψ i₀ = ((n : ℝ)*ρ₀)⁻¹ →
      Monotone x → (∀ i ∈ Icc lo hi, |x i-ψ i| ≤ (n : ℝ)^(β-1)) →
      StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)) →
      (∀ u ∈ Icc (lo : ℝ) (hi : ℝ), ∀ v ∈ Icc (lo : ℝ) (hi : ℝ),
        |ψ u-ψ v| ≤ (L/(n : ℝ))*|u-v|) →
      (∀ u ∈ Ioo (lo : ℝ) (hi : ℝ), DifferentiableAt ℝ ψ u ∧
        DifferentiableAt ℝ (deriv ψ) u ∧ DifferentiableAt ℝ (deriv (deriv ψ)) u ∧
        deriv ψ u ∈ Icc (l/(n : ℝ)) (L/(n : ℝ)) ∧
        |deriv (deriv ψ) u| ≤ B₁/((n : ℝ)^2*t₀) ∧
        |deriv (deriv (deriv ψ)) u| ≤ B₂/((n : ℝ)^3*t₀^2)) →
      let R := κ*G
      let μ := interpolationReferenceMeasure p lo hi ψ x
      letI : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hψ.measurable x
      let F := fun t e => (freeSpectralMeasureLaw μ t).real (Iic e)
      let γ := fun (t : ℝ) (i : Fin n) => classicalSpectralLocation (F t) (((i : ℝ)+p)/(n : ℝ))
      (∀ e ∈ Icc (q*ψ lo) (q*ψ hi), ∀ w : ℂ, 0 < w.im → |w.re-e| ≤ Real.sqrt t₀ →
        (spectralMeasureStieltjes μ w).im ≤ U ∧ ‖∫ y, (spectralCauchyKernel w y)^2 ∂μ‖ ≤ P/t₀) →
      CanonicalMixedBulkWindow μ 0 R T t₀ c D b U P ρ₀ ∧
      (∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
        (i : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) ∧
        CanonicalMixedInnerAnchorData μ 0 R T (((i : ℝ)+p)/(n : ℝ)) (ψ i)) ∧
      γ 0 i₀ = 0 ∧
      (∀ t ∈ Icc 0 T, ∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
        |γ t i-γ t i₀-(((i : ℝ)-(i₀ : ℝ))/(n : ℝ))/ρ₀| ≤ C/(n : ℝ)) ∧
      (∀ t ∈ Icc 0 T, ∀ i j : Fin n,
        |(i : ℝ)-(i₀ : ℝ)|+|(j : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
        |γ t j-γ t i-(((j : ℝ)-(i : ℝ))/(n : ℝ))/ρ₀| ≤ (2*C)/(n : ℝ)) := by
  intro c D b C
  filter_upwards [eventually_lsy_physical_mixed_anchors_with_wideWindow (B₂ := B₂) hδ hl hL hB₁ hU hP
    hκ hκ₁ ha hq hqa hCut hτ hK hβ hω₀ hω₁] with n hData
  intro p hp₀ hp₁ lo hi i₀ h k hLower hUpper ψ hψ x G t₀ T ρ₀ hG hT hBase hSource hShort hCnt
    hLeft hRight hCenter hMatch hMono hRigid hStrict hLip hDer R μ F γ hPole
  obtain ⟨hBulk,hAnchor,hZero,hGrid,hPair,_,_⟩ :=
    hData p hp₀ hp₁ lo hi i₀ h k hLower hUpper ψ hψ x G t₀ T ρ₀ hG hT hBase hSource hShort hCnt
      hLeft hRight hCenter hMatch hMono hRigid hStrict hLip hDer hPole
  exact ⟨hBulk,hAnchor,hZero,hGrid,hPair⟩

end LevyProbe
