module

public import Gaussian.CanonicalMixedInnerAnchorData
public import Gaussian.ActualInterpolationInitialCumulative
public import Gaussian.ActualInterpolationInitialDensity
public import Gaussian.ActualInterpolationInitialRank
public import Gaussian.ActualInterpolationPhysicalTimeBranch
public import Gaussian.FreeSpectralMeasureDistribution
public import Gaussian.LSYMixedClassicalTimeGrid

/-! The exact continuous-plus-atomic interpolation has the LSY centered lattice. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace LevyProbe

/-- The physical mixed reference law, using exact full ranks, obeys the
centered classical grid and signed pair spacing on the original time
and label powers. The initial label chart and the pole bounds give
the modulus down to time zero, including equality of the time exponents. -/
theorem interpolationReference_classical_grid_and_bulk
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi i₀ : Fin n} (h : lo < hi)
    (hi₀ : (i₀ : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ))
    {ψ : ℝ → ℝ} (hQ : Measurable ψ)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (particles : Fin n → ℝ)
    {E R r T t₀ c₀ C₀ B₁ B₂ L V P ρ₀ K τ ω₀ ω₁ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hL : 0 < L)
    (hB₁ : 0 ≤ B₁) (hP : 0 ≤ P) (hK : 0 ≤ K) (hτ : 0 < τ)
    (hClock : τ*(n : ℝ)^(ω₀-1) ≤ t₀) (hGap : ω₁ ≤ ω₀/2)
    (hShort : T ≤ K*(n : ℝ)^(ω₁-1)) (hRadius : Real.sqrt T < r) (hStable : T*(P/t₀) ≤ 1/4)
    (hψ : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), DifferentiableAt ℝ ψ x ∧
      DifferentiableAt ℝ (deriv ψ) x ∧ DifferentiableAt ℝ (deriv (deriv ψ)) x ∧
      deriv ψ x ∈ Icc (c₀/(n : ℝ)) (C₀/(n : ℝ)) ∧
      |deriv (deriv ψ) x| ≤ B₁/((n : ℝ)^2*t₀) ∧
      |deriv (deriv (deriv ψ)) x| ≤ B₂/((n : ℝ)^3*t₀^2))
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ),
      |ψ x-ψ y| ≤ (L/(n : ℝ))*|x-y|)
    (hCenter : ψ i₀ = E) (hMatch : deriv ψ i₀ = ((n : ℝ)*ρ₀)⁻¹)
    (hLeft : ∀ i < lo, particles i < E-R) (hRight : ∀ i > hi, E+R < particles i)
    (hPhysical : ∀ e ∈ Ioo (E-2*R) (E+2*R),
      ψ lo+Real.sqrt T+r ≤ e ∧ e+Real.sqrt T+r ≤ ψ hi) :
    let μ := interpolationReferenceMeasure p lo hi ψ particles
    let c := min (1/C₀) (L⁻¹/Real.pi)
    let D := max (1/c₀) (V/Real.pi)
    let b := (3/4 : ℝ)
    let A := max (B₁/c₀^3) (P/(b*Real.pi))
    let B := D*P/b
    let C := (A/c^3+B/c^2*K)/τ
    letI : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hQ particles
    let F := fun t e => (freeSpectralMeasureLaw μ t).real (Iic e)
    let γ := fun (t : ℝ) (i : Fin n) => classicalSpectralLocation (F t) (((i : ℝ)+p)/(n : ℝ))
    2*D*Real.sqrt T < c*(R/2) →
    (n : ℝ)^(ω₀/2-1) < c*(R/2) →
    (∀ w : ℂ, 0 < w.im → |w.re-E| ≤ 2*R+Real.sqrt T →
      (spectralMeasureStieltjes μ w).im ≤ V ∧ ‖∫ x, (spectralCauchyKernel w x)^2 ∂μ‖ ≤ P/t₀) →
    γ 0 i₀ = E ∧
    (∀ t ∈ Icc 0 T, ∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
      γ t i ∈ Ioo (γ t i₀-R/2) (γ t i₀+R/2) ∧ F t (γ t i) = ((i : ℝ)+p)/(n : ℝ) ∧
        |γ t i-γ t i₀-(((i : ℝ)-(i₀ : ℝ))/(n : ℝ))/ρ₀| ≤ C/(n : ℝ)) ∧
    (∀ t ∈ Icc 0 T, ∀ i j : Fin n,
      |(i : ℝ)-(i₀ : ℝ)|+|(j : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
      |γ t j-γ t i-(((j : ℝ)-(i : ℝ))/(n : ℝ))/ρ₀| ≤ (2*C)/(n : ℝ)) ∧
    CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀ ∧
    μ.real (Iic E) = ((i₀ : ℝ)+p)/(n : ℝ) ∧
    ∀ i : Fin n, (i : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) → |ψ i-E| ≤ R/4 →
      CanonicalMixedInnerAnchorData μ E R T (((i : ℝ)+p)/(n : ℝ)) (ψ i) := by
  intro μ c D b A B C F γ hWindowTime hWindowRank hPole
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hQ particles
  let w := interpolationExtendedPath lo hi ψ particles
  let J := Ioo (E-2*R) (E+2*R)
  let I := Icc (E-R) (E+R)
  let S := Ioc (0 : ℝ) T
  let N := (n : ℝ)
  have hn : 0 < n := Nat.zero_lt_of_lt lo.isLt
  have hN₀ : 0 < N := Nat.cast_pos.mpr hn
  have hN : 1 ≤ N := Nat.one_le_cast.mpr hn
  have ht₀ : 0 < t₀ := (mul_pos hτ (Real.rpow_pos_of_pos hN₀ _)).trans_le hClock
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hb : 0 < b := by unfold b; norm_num
  have hr : 0 < r := (Real.sqrt_nonneg T).trans_lt hRadius
  have hI : I ⊆ J := fun e he =>
    ⟨by linarith only [he.1,hR],by linarith only [he.2,hR]⟩
  have hE : E ∈ J := ⟨by change E-2*R < E; linarith only [hR],
    by change E < E+2*R; linarith only [hR]⟩
  have hQpos (x : ℝ) (hx : x ∈ Ioo (lo : ℝ) (hi : ℝ)) :
      0 < deriv ψ x := (div_pos hc₀ hN₀).trans_le (hψ x hx).2.2.2.1.1
  have hwM : Measurable w := measurable_interpolationExtendedPath lo hi hQ particles
  have hwEq : EqOn w ψ (Icc (lo : ℝ) (hi : ℝ)) :=
    fun e he => interpolationExtendedPath_of_mem ψ particles he
  have hMeasure : (interpolationBaseLabelMeasure p lo hi).map w = μ :=
    map_interpolationBaseLabelMeasure hp₀ hp₁ h.le hQ particles
  have hInitWindow : I ⊆ Ioo (ψ lo) (ψ hi) := by
    intro e he
    have hB := hPhysical e (hI he)
    exact ⟨by linarith only [hB.1,hr,Real.sqrt_nonneg T],
      by linarith only [hB.2,hr,Real.sqrt_nonneg T]⟩
  have hOuter (i : Fin n) (hOutside : i ∉ Icc lo hi) : w i ∉ I := by
    change interpolationExtendedPath lo hi ψ particles (i:ℝ) ∉ I
    rw [interpolationExtendedPath_rank_of_notMem ψ particles hOutside]
    by_cases hL : i < lo
    · exact fun he => (hLeft i hL).not_ge he.1
    · have hR : hi < i := lt_of_not_ge fun hle => hOutside ⟨le_of_not_gt hL,hle⟩
      exact fun he => (hRight i hR).not_ge he.2
  let q := classicalSpectralLocation (clampedCentralLabel (lo:ℝ) (hi:ℝ)
    (by exact_mod_cast h.le) ψ)
  let ρ := inverseTransportDensity N⁻¹ (deriv ψ) q
  let m := fun t e => freeSpectralMeasureStieltjes μ t (e:ℂ)
  have hFinRank := interpolationReferenceMeasure_real_Iic_path_of_exterior_separation hp₀ hp₁ h
    hQ hC hS (fun e he => (hψ e he).1.hasDerivAt) hQpos particles hi₀
    (fun i hi => (hLeft i hi).trans (by rw [hCenter]; linarith only [hR]))
    (fun i hi => (by rw [hCenter]; linarith only [hR] : ψ (i₀:ℝ) < E+R).trans (hRight i hi))
  rw [hCenter] at hFinRank
  have hInit := interpolationReference_initial_cumulative_chart hp₀ hp₁ h hwM hC hS hwEq
    ht₀ hc₀ hψ hR hInitWindow hOuter
  have hCdfZero : F 0 = fun e => μ.real (Iic e) := by
    funext e
    change (freeSpectralMeasureLaw μ 0).real (Iic e) = _
    rw [freeSpectralMeasureLaw_zero]
  have hCdfSame : (fun e => ((interpolationBaseLabelMeasure p lo hi).map w).real (Iic e)) =
      F 0 := by rw [hMeasure,hCdfZero]
  have hFZeroC : ContinuousOn (F 0) I :=
    hInit.2.1.congr (fun e _ => (congrFun hCdfSame e).symm)
  have hFZeroMass (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      F 0 y-F 0 x = ∫ e in x..y, ρ e := by
    rw [← congrFun hCdfSame y,← congrFun hCdfSame x]
    exact hInit.2.2.2.1 x hx y hy
  have hDensityMatch : ρ E = ρ₀ :=
    inverseTransportDensity_initial_center_eq hn (by exact_mod_cast h.le) hC hS hi₀ hCenter hMatch
  have hTime (t : ℝ) (ht : t ∈ S) : 0 < t ∧ Real.sqrt t < r ∧ t*(P/t₀) ≤ 1/4 :=
    ⟨ht.1,(Real.sqrt_le_sqrt ht.2).trans_lt hRadius,
      (mul_le_mul_of_nonneg_right ht.2 (div_nonneg hP ht₀.le)).trans hStable⟩
  have hGeo (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ J) :
      ψ lo+Real.sqrt t+r ≤ e ∧ e+Real.sqrt t+r ≤ ψ hi := by
    have hB := hPhysical e he
    have hSq := Real.sqrt_le_sqrt ht.2
    exact ⟨by linarith only [hB.1,hSq],by linarith only [hB.2,hSq]⟩
  have hBnd (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ J) (z : ℂ)
      (hz : 0 < z.im) (hze : |z.re-e| ≤ Real.sqrt t) :
      (spectralMeasureStieltjes μ z).im ≤ V ∧ ‖∫ x, (spectralCauchyKernel z x)^2 ∂μ‖ ≤ P/t₀ := by
    have he' : |e-E| ≤ 2*R := abs_le.mpr ⟨by linarith only [he.1],by linarith only [he.2]⟩
    exact hPole z hz ((abs_sub_le z.re e E).trans
      ((add_le_add (hze.trans (Real.sqrt_le_sqrt ht.2)) he').trans_eq (add_comm _ _)))
  obtain ⟨hJoint,hBranch,hPoleBound⟩ := interpolationReference_physical_real_time_branch hp₀ hp₁ h
    hQ hC hS particles (div_pos hL hN₀) hLip hTime hGeo hBnd
  have hScale : ((n : ℝ)*(L/(n : ℝ)))⁻¹ = L⁻¹ := by
    rw [mul_comm,div_mul_cancel₀ _ hN₀.ne']
  have hSpec (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ J) :
      c ≤ (m t e).im/Real.pi ∧ (m t e).im/Real.pi ≤ D ∧
      m t e = spectralMeasureStieltjes μ ((e:ℂ)+(t:ℂ)*m t e) ∧
      F t e = spectralMeasureFreeCDFAt μ t (e:ℂ) (m t e) := by
    obtain ⟨hFloor,hTop,hFix,hBoundary⟩ := hBranch t ht e he
    rw [hScale] at hFloor
    have hP : 0 < (m t e).im := (inv_pos.mpr hL).trans_le hFloor
    have hw : 0 < ((e:ℂ)+(t:ℂ)*m t e).im := by
      rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
      exact mul_pos ht.1 hP
    exact ⟨(min_le_right _ _).trans (div_le_div_of_nonneg_right hFloor Real.pi_pos.le),
      (div_le_div_of_nonneg_right hTop Real.pi_pos.le).trans (le_max_right _ _),hFix.symm,
      freeSpectralMeasureLaw_CDF_eq_physical μ ht.1 hw hBoundary⟩
  have hLimit (e : ℝ → ℝ) (he : Tendsto e (𝓝[S] 0) (𝓝 E)) :
      Tendsto (fun t => (m t (e t)).im/Real.pi) (𝓝[S] 0) (𝓝 (ρ E)) := by
    have hTendsto : Tendsto (fun t : ℝ => t) (𝓝[S] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hFix : ∀ᶠ t in 𝓝[S] 0, 0 < t ∧ 0 < (m t (e t)).im ∧
        spectralMeasureStieltjes ((interpolationBaseLabelMeasure p lo hi).map w)
          ((e t:ℂ)+(t:ℂ)*m t (e t)) = m t (e t) := by
      filter_upwards [self_mem_nhdsWithin,he.eventually (isOpen_Ioo.mem_nhds hE)] with t ht hEq
      have h := hBranch t ht (e t) hEq
      refine ⟨ht.1,(inv_pos.mpr (mul_pos hN₀ (div_pos hL hN₀))).trans_le h.1,?_⟩
      rw [hMeasure]
      exact h.2.2.1
    exact tendsto_interpolationReference_initial_density hp₀ hp₁ h hwM hC hS hwEq
      (fun x hx => (hψ x hx).1.hasDerivAt)
      (fun x hx => (hψ x hx).2.1.continuousAt.continuousWithinAt)
      (div_pos hc₀ hN₀) (fun x hx => (hψ x hx).2.2.2.1.1)
      hR hInitWindow hOuter hTendsto he hFix
  have hMon (t : ℝ) (_ : t ∈ Icc 0 T) : Monotone (F t) := by
    intro x y hxy
    exact measureReal_mono (Iic_subset_Iic.mpr hxy) (measure_ne_top (freeSpectralMeasureLaw μ t) _)
  obtain ⟨hZero,hGrid,hGaps⟩ := lsy_mixed_classical_time_grid_of_physical_data μ hN hR hT.le hc hb hP
    (div_nonneg hB₁ (by positivity)) hK hτ hClock hGap hShort hWindowTime hWindowRank hFinRank.1
    hMon (congrFun hCdfZero E) hFZeroC hInit.2.2.1 hFZeroMass
    (fun e he => ⟨(min_le_left _ _).trans (hInit.2.2.2.2.1 e he).1,
      (hInit.2.2.2.2.1 e he).2.trans (le_max_left _ _)⟩)
    hInit.2.2.2.2.2 hDensityMatch hJoint hSpec hPoleBound hLimit
  have hRank (i : Fin n) :
      μ.real (Iic E)+((i : ℝ)-(i₀ : ℝ))/N = ((i : ℝ)+p)/N := by
    rw [hFinRank.2]
    ring
  have hγ (t : ℝ) (i : Fin n) :
      classicalSpectralLocation (F t) (μ.real (Iic E)+((i : ℝ)-(i₀ : ℝ))/N) = γ t i := by
    rw [hRank]
  have hγ₀ (t : ℝ) : classicalSpectralLocation (F t) (μ.real (Iic E)+0/N) = γ t i₀ := by
    simpa only [sub_self] using hγ t i₀
  have hBulk : CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀ := by
    have hInitBounds (e : ℝ) (he : e ∈ I) : c ≤ ρ e :=
      (min_le_left _ _).trans ((hInit.2.2.2.2.1 e he).1)
    have hInitGrow := bulk_cumulative_growth_of_density_floor hInit.2.2.1 hFZeroMass hInitBounds
    have hInitUpper (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) (hxy : x ≤ y) :
        F 0 y-F 0 x ≤ D*(y-x) := by
      have hSub : uIcc x y ⊆ I := uIcc_subset_Icc hx hy
      have hConst : Continuous (fun _ : ℝ => D) := continuous_const
      have hDom (e : ℝ) (he : e ∈ Icc x y) : ρ e ≤ D :=
        (hInit.2.2.2.2.1 e (hSub (by simpa only [uIcc_of_le hxy] using he))).2.trans
          (show 1/c₀ ≤ D from le_max_left _ _)
      have h := intervalIntegral.integral_mono_on (μ := volume) (f := ρ) hxy
        ((hInit.2.2.1.mono hSub).intervalIntegrable) (hConst.intervalIntegrable x y) hDom
      rw [hFZeroMass x hx y hy]
      simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm D] using h
    have hD : 0 ≤ D := (by positivity : 0 ≤ 1/c₀).trans (le_max_left _ _)
    apply canonicalMixedBulkWindow_of_physical_bounds μ hT.le hR ht₀ hc hD hb hP
      (hWindowTime.trans (by nlinarith only [mul_pos hc hR])) hFinRank.1
    · rw [← hCdfZero]
      exact hFZeroC
    · intro x hx y hy hxy
      simpa only [hCdfZero] using And.intro (hInitGrow x hx y hy hxy) (hInitUpper x hx y hy hxy)
    · exact hJoint
    · intro t ht e he
      exact ⟨(hSpec t ht e he).1,(hSpec t ht e he).2.1,(hBranch t ht e he).2.2⟩
    · exact hPoleBound
    · exact hPole
    · intro z hz
      rw [← hDensityMatch]
      exact hLimit z hz
  refine ⟨(hγ₀ 0).symm.trans hZero,?_,?_,hBulk,hFinRank.2,?_⟩
  · intro t ht i hi
    have hh := hGrid t ht ((i : ℝ)-(i₀ : ℝ)) hi
    simpa only [hγ,hγ₀,hRank] using hh
  · intro t ht i j hij
    have hh := hGaps t ht ((i : ℝ)-(i₀ : ℝ)) ((j : ℝ)-(i₀ : ℝ)) hij
    have hSub : ((j : ℝ)-(i₀ : ℝ))-((i : ℝ)-(i₀ : ℝ)) = (j : ℝ)-(i : ℝ) := by ring
    simpa only [hγ,hSub] using hh
  · intro i hi hLocal
    have hLo : E-R < ψ i := by linarith only [(abs_le.mp hLocal).1,hR]
    have hHi : ψ i < E+R := by linarith only [(abs_le.mp hLocal).2,hR]
    obtain ⟨hAtom,hInitRank⟩ := interpolationReferenceMeasure_real_Iic_path_of_exterior_separation
      hp₀ hp₁ h hQ hC hS (fun e he => (hψ e he).1.hasDerivAt) hQpos particles hi
      (fun j hj => (hLeft j hj).trans hLo) (fun j hj => hHi.trans (hRight j hj))
    exact canonicalMixedInnerAnchorData_of_initial_rank μ hT.le hR ht₀ hc
      ((by positivity : 0 ≤ 1/c₀).trans (le_max_left _ _)) hP hBulk hLocal hWindowTime hAtom hInitRank

/-- The classical grid and signed pair spacing of the exact mixed reference law. -/
theorem interpolationReference_classical_grid
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi i₀ : Fin n} (h : lo < hi)
    (hi₀ : (i₀ : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ))
    {ψ : ℝ → ℝ} (hQ : Measurable ψ)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (particles : Fin n → ℝ)
    {E R r T t₀ c₀ C₀ B₁ B₂ L V P ρ₀ K τ ω₀ ω₁ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hL : 0 < L)
    (hB₁ : 0 ≤ B₁) (hP : 0 ≤ P) (hK : 0 ≤ K) (hτ : 0 < τ)
    (hClock : τ*(n : ℝ)^(ω₀-1) ≤ t₀) (hGap : ω₁ ≤ ω₀/2)
    (hShort : T ≤ K*(n : ℝ)^(ω₁-1)) (hRadius : Real.sqrt T < r) (hStable : T*(P/t₀) ≤ 1/4)
    (hψ : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), DifferentiableAt ℝ ψ x ∧
      DifferentiableAt ℝ (deriv ψ) x ∧ DifferentiableAt ℝ (deriv (deriv ψ)) x ∧
      deriv ψ x ∈ Icc (c₀/(n : ℝ)) (C₀/(n : ℝ)) ∧
      |deriv (deriv ψ) x| ≤ B₁/((n : ℝ)^2*t₀) ∧
      |deriv (deriv (deriv ψ)) x| ≤ B₂/((n : ℝ)^3*t₀^2))
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ),
      |ψ x-ψ y| ≤ (L/(n : ℝ))*|x-y|)
    (hCenter : ψ i₀ = E) (hMatch : deriv ψ i₀ = ((n : ℝ)*ρ₀)⁻¹)
    (hLeft : ∀ i < lo, particles i < E-R) (hRight : ∀ i > hi, E+R < particles i)
    (hPhysical : ∀ e ∈ Ioo (E-2*R) (E+2*R),
      ψ lo+Real.sqrt T+r ≤ e ∧ e+Real.sqrt T+r ≤ ψ hi) :
    let μ := interpolationReferenceMeasure p lo hi ψ particles
    let c := min (1/C₀) (L⁻¹/Real.pi)
    let D := max (1/c₀) (V/Real.pi)
    let b := (3/4 : ℝ)
    let A := max (B₁/c₀^3) (P/(b*Real.pi))
    let B := D*P/b
    let C := (A/c^3+B/c^2*K)/τ
    letI : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hQ particles
    let F := fun t e => (freeSpectralMeasureLaw μ t).real (Iic e)
    let γ := fun (t : ℝ) (i : Fin n) => classicalSpectralLocation (F t) (((i : ℝ)+p)/(n : ℝ))
    2*D*Real.sqrt T < c*(R/2) →
    (n : ℝ)^(ω₀/2-1) < c*(R/2) →
    (∀ w : ℂ, 0 < w.im → |w.re-E| ≤ 2*R+Real.sqrt T →
      (spectralMeasureStieltjes μ w).im ≤ V ∧ ‖∫ x, (spectralCauchyKernel w x)^2 ∂μ‖ ≤ P/t₀) →
    γ 0 i₀ = E ∧
    (∀ t ∈ Icc 0 T, ∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
      γ t i ∈ Ioo (γ t i₀-R/2) (γ t i₀+R/2) ∧ F t (γ t i) = ((i : ℝ)+p)/(n : ℝ) ∧
        |γ t i-γ t i₀-(((i : ℝ)-(i₀ : ℝ))/(n : ℝ))/ρ₀| ≤ C/(n : ℝ)) ∧
    (∀ t ∈ Icc 0 T, ∀ i j : Fin n,
      |(i : ℝ)-(i₀ : ℝ)|+|(j : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
      |γ t j-γ t i-(((j : ℝ)-(i : ℝ))/(n : ℝ))/ρ₀| ≤ (2*C)/(n : ℝ)) := by
  intro μ c D b A B C F γ hWindowTime hWindowRank hPole
  obtain ⟨hZero,hGrid,hGaps,_,_,_⟩ := interpolationReference_classical_grid_and_bulk
    hp₀ hp₁ h hi₀ hQ hC hS particles hR hT hc₀ hC₀ hL hB₁ hP hK hτ hClock hGap hShort
    hRadius hStable hψ hLip hCenter hMatch hLeft hRight hPhysical hWindowTime hWindowRank hPole
  exact ⟨hZero,hGrid,hGaps⟩

end LevyProbe
