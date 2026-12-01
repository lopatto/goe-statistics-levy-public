module

public import Gaussian.InitialQuantileRankWindow
public import Gaussian.AffineQuantileChartDerivatives
public import Gaussian.NativeDensitySecondBounds
public import Gaussian.NativeInitialRankBracketing
public import Gaussian.SemicircleDensityDerivatives
public import Gaussian.SemicircleCenterSpacing

/-! The original deformed and GOE quantile paths define a uniform affine initial chart. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- After matching the native center and density to the GOE center, the
two exact rank paths give an affine mixed chart with uniform first through
third derivatives. The GOE offset is chosen for the true median rank
even when the original deformed center has a different finite label. -/
theorem eventually_lsy_original_affine_initial_quantiles {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let c := 1/A
    let b := min 1 (c/(A*(1+(4*A^2)^2)))
    let d := min (c/Real.pi) (1/(2*Real.pi))
    let D := max (A/Real.pi) (1/Real.pi)
    let B₁ := max 1 (1/(b*Real.pi))
    let B₂ := max 1 (2/(c*b^3*Real.pi))
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (u : UpperEntries n) (r η₀ t₀ : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → RegularAt u 0 r η₀ 1 A →
      (n : ℝ)^δ*η₀ ≤ t₀ → t₀ ≤ (n : ℝ)^(-δ)*r^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) → ∀ (ht₀ : 0 < t₀) (i₀ : Fin n),
      freeClassicalLocation u t₀ i₀ = 0 → freeDensity u t₀ 0 = semicircleDensity 0 →
      letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      let F := fun E : ℝ => freeBranchCDF (eigenvalue u) ht₀ (E : ℂ)
      let p := if Even n then (1 : ℝ) else 1/2
      let q := (n : ℝ)/2-(i₀ : ℝ)
      let X := classicalSpectralLabel F (n : ℝ) p
      let Y := classicalSpectralLabel semicircleCumulativeMass (n : ℝ) q
      let ψ := fun a => affineSpectralPosition X (fun x => Y x-X x) a
      let J := Ioo ((i₀ : ℝ)-(n : ℝ)*(d*(r/4))) ((i₀ : ℝ)+(n : ℝ)*(d*(r/4)))
      (∀ x ∈ J, X x ∈ Ioo (-r/4) (r/4) ∧ Y x ∈ Ioo (-r/4) (r/4)) ∧
      (∀ a : ℝ, ψ a i₀ = 0 ∧ HasDerivAt (ψ a) ((n : ℝ)*semicircleDensity 0)⁻¹ i₀) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ x ∈ J,
        DifferentiableAt ℝ (ψ a) x ∧ DifferentiableAt ℝ (deriv (ψ a)) x ∧
        DifferentiableAt ℝ (deriv (deriv (ψ a))) x ∧
        deriv (ψ a) x ∈ Icc (1/((n : ℝ)*D)) (1/((n : ℝ)*d)) ∧
        |deriv (deriv (ψ a)) x| ≤ (B₁/d^3)/((n : ℝ)^2*t₀) ∧
        |deriv (deriv (deriv (ψ a))) x| ≤ ((3*B₁^2+D*B₂)/d^5)/((n : ℝ)^3*t₀^2)) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ lo hi : ℝ, Icc lo hi ⊆ J →
        ContinuousOn (ψ a) (Icc lo hi) ∧ StrictMonoOn (ψ a) (Icc lo hi) ∧
        ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi,
          |ψ a x-ψ a y| ≤ (1/((n : ℝ)*d))*|x-y| := by
  intro c b d D B₁ B₂
  have hA₀ := zero_lt_one.trans hA
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hD : 0 < D := (by positivity : 0 < A/Real.pi).trans_le (le_max_left _ _)
  have hProof := eventually_freeDensity_native_first_second_bounds hδ hA
  filter_upwards [hProof] with n hNative
  intro hn u r η₀ t₀ hr hr₁ hη₀ hReg hT₀ hT₁ hDiag ht₀ i₀ hCenter hMatch
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro F p q X Y ψ J
  let N := (n : ℝ)
  let EWin := Ioo (-r/2) (r/2)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have ht₁ : t₀ ≤ 1 := hT₁.trans ((mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos hN₁
    (neg_nonpos.mpr hδ.le)) (pow_le_pow_left₀ hr.le hr₁ 2) (sq_nonneg r) zero_le_one).trans_eq
      (by norm_num))
  have hNproof (E : ℝ) (hE : E ∈ Icc (-r/2) (r/2)) :=
    hNative u 0 r η₀ t₀ hr hr₁ hη₀ hReg hT₀ hT₁ hDiag E (by
      simpa only [zero_sub,zero_add,neg_div] using hE)
  have hScProof (E : ℝ) (hE : E ∈ Icc (-r/2) (r/2)) :=
    semicircleDensity_derivative_bounds_unit (x := E) (abs_le.mpr
      ⟨by linarith only [hE.1,hr₁],by linarith only [hE.2,hr₁]⟩)
  have hFcont : Continuous F := (continuous_freeBranchCDF (eigenvalue u) ht₀).comp Complex.continuous_ofReal
  have hFmono : Monotone F := monotone_freeBranchCDF (eigenvalue u) ht₀
  have hFd (E : ℝ) : HasDerivAt F (freeDensity u t₀ E) E := hasDerivAt_freeBranchCDF_real hn u ht₀ E
  have hFfloor (E : ℝ) (hE : E ∈ Icc (-r/2) (r/2)) : d ≤ freeDensity u t₀ E :=
    (min_le_left _ _).trans (hNproof E hE).1
  have hGfloor (E : ℝ) (hE : E ∈ Icc (-r/2) (r/2)) : d ≤ semicircleDensity E :=
    (min_le_right _ _).trans (hScProof E hE).1
  have hFStrict : StrictMonoOn F EWin := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hFcont.continuousOn
    rw [isOpen_Ioo.interior_eq]
    intro E hE
    rw [(hFd E).deriv]
    exact hd.trans_le (hFfloor E (Ioo_subset_Icc_self hE))
  have hGStrict : StrictMonoOn semicircleCumulativeMass EWin := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) continuous_semicircleCumulativeMass.continuousOn
    rw [isOpen_Ioo.interior_eq]
    intro E hE
    rw [(hasDerivAt_semicircleCumulativeMass E).deriv]
    exact hd.trans_le (hGfloor E (Ioo_subset_Icc_self hE))
  have hFRank : F 0 = ((i₀ : ℝ)+p)/N := by
    have h := freeBranchCDF_freeClassicalLocation hn u ht₀ i₀
    rw [hCenter,Complex.ofReal_zero] at h
    exact h
  have hGRank : semicircleCumulativeMass 0 = ((i₀ : ℝ)+q)/N := by
    rw [semicircleCumulativeMass_zero,show (i₀ : ℝ)+q=N/2 by unfold q N; ring]
    field_simp [hN.ne']
  have hSmall (x : ℝ) (hx : x ∈ J) : |x-(i₀ : ℝ)| < N*(d*(r/4)) :=
    abs_lt.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hInner : Icc (-r/4) (r/4) ⊆ Icc (-r/2) (r/2) := fun e he =>
    ⟨by linarith only [he.1,hr],by linarith only [he.2,hr]⟩
  have hBulk : Ioo (-r/4) (r/4) ⊆ EWin := fun e he =>
    ⟨by linarith only [he.1,hr],by linarith only [he.2,hr]⟩
  have hXF (x : ℝ) (hx : x ∈ J) : X x ∈ Ioo (-r/4) (r/4) ∧ F (X x) = (x+p)/N := by
    have h := classicalSpectralLabel_mem_of_center_density_floor hFcont hFmono hN
      (div_pos hr (by norm_num : 0 < (4 : ℝ))) hd hFRank
      (fun e _ => hFd e) (fun e he => hFfloor e (hInner (by simpa only [zero_sub,zero_add,neg_div] using he)))
      (hSmall x hx)
    simpa only [zero_sub,zero_add,neg_div] using And.intro h.1 h.2.1
  have hYG (x : ℝ) (hx : x ∈ J) :
      Y x ∈ Ioo (-r/4) (r/4) ∧ semicircleCumulativeMass (Y x) = (x+q)/N := by
    have h := classicalSpectralLabel_mem_of_center_density_floor continuous_semicircleCumulativeMass
      monotone_semicircleCumulativeMass hN (div_pos hr (by norm_num : 0 < (4 : ℝ))) hd hGRank
      (fun e _ => hasDerivAt_semicircleCumulativeMass e)
      (fun e he => hGfloor e (hInner (by simpa only [zero_sub,zero_add,neg_div] using he)))
      (hSmall x hx)
    simpa only [zero_sub,zero_add,neg_div] using And.intro h.1 h.2.1
  have hBoundsF (e : ℝ) (he : e ∈ EWin) :
      freeDensity u t₀ e ∈ Icc d D ∧ DifferentiableAt ℝ (freeDensity u t₀) e ∧
      DifferentiableAt ℝ (deriv (freeDensity u t₀)) e ∧
      |deriv (freeDensity u t₀) e| ≤ B₁/t₀ ∧
      |deriv (deriv (freeDensity u t₀)) e| ≤ B₂/t₀^2 := by
    have h := hNproof e (Ioo_subset_Icc_self he)
    exact ⟨⟨(min_le_left _ _).trans h.1,h.2.1.trans (le_max_left _ _)⟩,
      h.2.2.1,h.2.2.2.1,
      h.2.2.2.2.1.trans (div_le_div_of_nonneg_right (le_max_right _ _) ht₀.le),
      h.2.2.2.2.2.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
  have hBoundsG (e : ℝ) (he : e ∈ EWin) :
      semicircleDensity e ∈ Icc d D ∧ DifferentiableAt ℝ semicircleDensity e ∧
      DifferentiableAt ℝ (deriv semicircleDensity) e ∧ |deriv semicircleDensity e| ≤ B₁/t₀ ∧
      |deriv (deriv semicircleDensity) e| ≤ B₂/t₀^2 := by
    have h := hScProof e (Ioo_subset_Icc_self he)
    have hB : t₀ ≤ B₁ := ht₁.trans (le_max_left _ _)
    have hB' : t₀^2 ≤ B₂ := (pow_le_pow_left₀ ht₀.le ht₁ 2).trans
      (by simpa only [one_pow] using le_max_left 1 (2/(c*b^3*Real.pi)))
    exact ⟨⟨(min_le_right _ _).trans h.1,h.2.1.trans (le_max_right _ _)⟩,
      h.2.2.1,h.2.2.2.1,h.2.2.2.2.1.trans ((le_div_iff₀ ht₀).mpr (by simpa only [one_mul])),
      h.2.2.2.2.2.trans ((le_div_iff₀ (sq_pos_of_pos ht₀)).mpr (by simpa only [one_mul]))⟩
  have hDX := classicalSpectralLabel_derivative_bounds_of_density hFcont hFmono hFStrict hN ht₀ hd
    (fun e _ => hFd e) hBoundsF (isOpen_Ioo : IsOpen J)
    (fun x hx => ⟨hBulk (hXF x hx).1,(hXF x hx).2⟩)
  have hDY := classicalSpectralLabel_derivative_bounds_of_density continuous_semicircleCumulativeMass
    monotone_semicircleCumulativeMass hGStrict hN ht₀ hd
    (fun e _ => hasDerivAt_semicircleCumulativeMass e) hBoundsG (isOpen_Ioo : IsOpen J)
    (fun x hx => ⟨hBulk (hYG x hx).1,(hYG x hx).2⟩)
  have hDψ (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :=
    affineSpectralPosition_derivative_bounds (isOpen_Ioo : IsOpen J) ha.1 ha.2 hDX hDY
  have hZ : (0 : ℝ) ∈ EWin := ⟨by linarith only [hr],half_pos hr⟩
  have hCenter' (a : ℝ) := affineClassicalSpectralLabel_center_matched (a := a)
    hFcont continuous_semicircleCumulativeMass hFmono monotone_semicircleCumulativeMass
    hFStrict hGStrict hZ hZ (by rw [semicircleDensity_zero]; positivity) hFRank hGRank
    (hMatch ▸ hFd 0) (hasDerivAt_semicircleCumulativeMass 0)
  refine ⟨fun x hx => ⟨(hXF x hx).1,(hYG x hx).1⟩,hCenter',?_,?_⟩
  · intro a ha x hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hDψ a ha x hx
    exact ⟨h₁,h₂,h₃,h₄,h₅.trans_eq (by ring),h₆.trans_eq (by ring)⟩
  intro a ha lo hi hSub
  have hD' := affineSpectralPosition_biLipschitz_of_derivative_bounds ha.1 ha.2
    (one_div_pos.mpr (mul_pos hN hD))
    (fun x hx => (hDX x (hSub hx)).1.hasDerivAt) (fun x hx => (hDY x (hSub hx)).1.hasDerivAt)
    (fun x hx => (hDX x (hSub hx)).2.2.2.1) (fun x hx => (hDY x (hSub hx)).2.2.2.1)
  exact ⟨hD'.1,hD'.2.1,fun x hx y hy => (hD'.2.2 x hx y hy).2⟩

end LevyProbe
