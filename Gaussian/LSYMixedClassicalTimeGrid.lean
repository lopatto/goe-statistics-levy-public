module

public import Gaussian.LSYMixedClassicalGrid
public import Gaussian.MixedClassicalCenterBracket
public import Gaussian.SpectralMeasureBulkDensityChart
public import Gaussian.SpectralMeasureMaterialDensity

/-! The centered short-range lattice from the exact mixed physical free branch. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace LevyProbe

/-- The exact mixed reference has the centered classical grid once its
physical bulk bounds and matched initial density are supplied. The local
density and cumulative continuity are consequences of those bounds. -/
theorem lsy_mixed_classical_time_grid_of_physical_data
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {N E R T t₀ c D b L A₀ ρ₀ K τ ω₀ ω₁ : ℝ}
    (hN : 1 ≤ N) (hR : 0 < R) (hT : 0 ≤ T) (hc : 0 < c) (hb : 0 < b)
    (hL : 0 ≤ L) (hA₀ : 0 ≤ A₀) (hK : 0 ≤ K) (hτ : 0 < τ) (hClock : τ*N^(ω₀-1) ≤ t₀)
    (hGap : ω₁ ≤ ω₀/2) (hShort : T ≤ K*N^(ω₁-1))
    (hWindowTime : 2*D*Real.sqrt T < c*(R/2)) (hWindowRank : N^(ω₀/2-1) < c*(R/2))
    (hAtom : μ {E} = 0)
    {F : ℝ → ℝ → ℝ} {ρ_init : ℝ → ℝ} {m : ℝ → ℝ → ℂ}
    (hMono : ∀ t ∈ Icc 0 T, Monotone (F t))
    (hF₀ : F 0 E = μ.real (Iic E))
    (hF₀C : ContinuousOn (F 0) (Icc (E-R) (E+R)))
    (hInitC : ContinuousOn ρ_init (Icc (E-R) (E+R)))
    (hInitMass : ∀ x ∈ Icc (E-R) (E+R), ∀ y ∈ Icc (E-R) (E+R),
      F 0 y-F 0 x = ∫ e in x..y, ρ_init e)
    (hInitBounds : ∀ e ∈ Icc (E-R) (E+R), c ≤ ρ_init e ∧ ρ_init e ≤ D)
    (hInitSlope : ∀ x ∈ Icc (E-R) (E+R), ∀ y ∈ Icc (E-R) (E+R),
      |ρ_init y-ρ_init x| ≤ (A₀/t₀)*|y-x|)
    (hMatch : ρ_init E = ρ₀)
    (hBranchC : ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) (Ioc 0 T ×ˢ Ioo (E-2*R) (E+2*R)))
    (hBranch : ∀ t ∈ Ioc 0 T, ∀ e ∈ Ioo (E-2*R) (E+2*R),
      c ≤ (m t e).im/Real.pi ∧ (m t e).im/Real.pi ≤ D ∧
      m t e = spectralMeasureStieltjes μ ((e : ℂ)+(t : ℂ)*m t e) ∧
      F t e = spectralMeasureFreeCDFAt μ t (e : ℂ) (m t e))
    (hStable : ∀ t ∈ Ioc 0 T, ∀ e ∈ Ioo (E-2*R) (E+2*R),
      let w := (e : ℂ)+(t : ℂ)*m t e
      let S := ∫ a, (spectralCauchyKernel w a)^2 ∂μ
      ‖S‖ ≤ L/t₀ ∧ b ≤ (1-(t : ℂ)*S).re)
    (hInitLimit : ∀ e : ℝ → ℝ, Tendsto e (𝓝[Ioc 0 T] 0) (𝓝 E) →
      Tendsto (fun t => (m t (e t)).im/Real.pi) (𝓝[Ioc 0 T] 0) (𝓝 (ρ_init E))) :
    let p := μ.real (Iic E)
    let γ := fun (t j : ℝ) => classicalSpectralLocation (F t) (p+j/N)
    let A := max A₀ (L/(b*Real.pi))
    let B := D*L/b
    let C := (A/c^3+B/c^2*K)/τ
    γ 0 0 = E ∧
    (∀ t ∈ Icc 0 T, ∀ j : ℝ, |j| ≤ N^(ω₀/2) →
      γ t j ∈ Ioo (γ t 0-R/2) (γ t 0+R/2) ∧ F t (γ t j) = p+j/N ∧
        |γ t j-γ t 0-(j/N)/ρ₀| ≤ C/N) ∧
    (∀ t ∈ Icc 0 T, ∀ j k : ℝ, |j|+|k| ≤ N^(ω₀/2) →
      |γ t k-γ t j-((k-j)/N)/ρ₀| ≤ (2*C)/N) := by
  intro p γ A B C
  let I := Icc (E-R) (E+R)
  let J := Ioo (E-2*R) (E+2*R)
  let S := Ioc (0 : ℝ) T
  let ρ := fun t e => if t = 0 then ρ_init e else (m t e).im/Real.pi
  have hN₀ := zero_lt_one.trans_le hN
  have ht₀ : 0 < t₀ := (mul_pos hτ (Real.rpow_pos_of_pos hN₀ _)).trans_le hClock
  have hEI : E ∈ I := ⟨sub_le_self _ hR.le,le_add_of_nonneg_right hR.le⟩
  have hInc : I ⊆ J := fun _ he =>
    ⟨by linarith only [he.1,hR],by linarith only [he.2,hR]⟩
  have hD : 0 ≤ D := hc.le.trans ((hInitBounds E hEI).1.trans (hInitBounds E hEI).2)
  have hAB : 0 ≤ A ∧ 0 ≤ B := ⟨hA₀.trans (le_max_left _ _),by positivity⟩
  have hcρ : c ≤ ρ₀ := hMatch ▸ (hInitBounds E hEI).1
  have hPos (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ J) : 0 < (m t e).im :=
    (div_pos_iff_of_pos_right Real.pi_pos).mp (hc.trans_le (hBranch t ht e he).1)
  have hmSpace (t : ℝ) (ht : t ∈ S) : ContinuousOn (m t) J := by
    have h := hBranchC.comp' (continuous_const.prodMk continuous_id).continuousOn
      (fun e he => ⟨ht,he⟩)
    exact h
  have hmTime (e : ℝ) (he : e ∈ J) : ContinuousOn (fun t => m t e) S := by
    have h := hBranchC.comp' (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht,he⟩)
    exact h
  have hChart (t : ℝ) (ht : t ∈ Icc 0 T) :
      ContinuousOn (F t) I ∧ ContinuousOn (ρ t) I ∧
      (∀ x ∈ I, ∀ y ∈ I, F t y-F t x = ∫ e in x..y, ρ t e) ∧
      (∀ e ∈ I, c ≤ ρ t e) ∧
      (∀ x ∈ I, ∀ y ∈ I, |ρ t y-ρ t x| ≤ (A/t₀)*|y-x|) := by
    rcases lt_or_eq_of_le ht.1 with htPos|htEq
    · have htS : t ∈ S := ⟨htPos,ht.2⟩
      have hChart₀ := spectralMeasure_bulkDensityChart_of_physical_bounds μ htPos hb (hmSpace t htS)
        (fun e he => ⟨hPos t htS e he,(hBranch t htS e he).2.2.1⟩) (hStable t htS)
      let f := fun e : ℝ => spectralMeasureFreeCDFAt μ t (e : ℂ) (m t e)
      have hEq : EqOn f (F t) I := fun e he => (hBranch t htS e (hInc he)).2.2.2.symm
      have hRho : ρ t = fun e => (m t e).im/Real.pi := by
        funext e
        simp only [ρ,ite_eq_right htPos.ne']
      rw [hRho]
      refine ⟨(hChart₀.1.mono hInc).congr hEq.symm,hChart₀.2.1.mono hInc,?_,
        (fun e he => (hBranch t htS e (hInc he)).1),?_⟩
      · intro x hx y hy
        rw [← hEq hx,← hEq hy]
        exact hChart₀.2.2.1 x (hInc hx) y (hInc hy)
      · intro x hx y hy
        refine (hChart₀.2.2.2 x (hInc hx) y (hInc hy)).trans ?_
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        rw [show (L/t₀)/(b*Real.pi)=(L/(b*Real.pi))/t₀ by ring]
        exact div_le_div_of_nonneg_right (le_max_right _ _) ht₀.le
    · subst t
      have hRho : ρ 0 = ρ_init := by funext e; simp only [ρ,ite_eq_left rfl]
      rw [hRho]
      refine ⟨hF₀C,hInitC,hInitMass,(fun e he => (hInitBounds e he).1),?_⟩
      intro x hx y hy
      exact (hInitSlope x hx y hy).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left _ _) ht₀.le) (abs_nonneg _))
  have hSmallSub : Icc (E-R/2) (E+R/2) ⊆ I := fun e he =>
    ⟨by linarith only [he.1,hR],by linarith only [he.2,hR]⟩
  have hGrow (t : ℝ) (ht : t ∈ Icc 0 T) :=
    bulk_cumulative_growth_of_density_floor (hChart t ht).2.1 (hChart t ht).2.2.1 (hChart t ht).2.2.2.1
  have hRep (t : ℝ) (ht : t ∈ Icc 0 T) :
      F t E = spectralMeasureFreeCDFAt μ t (E : ℂ) (m t E) := by
    rcases lt_or_eq_of_le ht.1 with ht'|he
    · exact (hBranch t ⟨ht',ht.2⟩ E (hInc hEI)).2.2.2
    · subst t
      exact hF₀.trans (spectralMeasureFreeCDFAt_zero_real_eq_measureReal_Iic μ E (m 0 E)).symm
  obtain ⟨hCenterRaw,hAtZero⟩ := mixedClassicalLocation_mem_Ioo_and_rank_near_initial μ hT hD
    (half_pos hR) hc hAtom (hmTime E (hInc hEI))
    (fun t ht => ⟨hPos t ht E (hInc hEI),(hBranch t ht E (hInc hEI)).2.1,
      (hBranch t ht E (hInc hEI)).2.2.1.symm⟩) hRep hMono
    (fun t ht => (hChart t ht).1.mono hSmallSub)
    (fun t ht x hx y hy hxy => hGrow t ht x (hSmallSub hx) y (hSmallSub hy) hxy)
    (q := 0) (by simpa only [abs_zero,zero_add] using hWindowTime)
  obtain ⟨hStart,hCenterLimit⟩ := hAtZero rfl
  have hCenter (t : ℝ) (ht : t ∈ Icc 0 T) :
      γ t 0 ∈ Ioo (E-R/2) (E+R/2) ∧ F t (γ t 0) = p := by
    have h := hCenterRaw t ht
    exact ⟨by simpa only [γ,zero_div,add_zero] using h.1,
      by simpa only [γ,zero_div,add_zero] using h.2.1⟩
  have hStart' : γ 0 0 = E := by simpa only [γ,zero_div,add_zero] using hStart
  have hCenterLimit' : Tendsto (fun t => γ t 0) (𝓝[Ioc 0 T] 0) (𝓝 E) := by
    simpa only [γ,zero_div,add_zero] using hCenterLimit
  have hWin (t : ℝ) (ht : t ∈ S) : γ t 0 ∈ J :=
    hInc (hSmallSub (Ioo_subset_Icc_self (hCenter t (Ioc_subset_Icc_self ht)).1))
  have hRank (t : ℝ) (ht : t ∈ S) :
      spectralMeasureFreeCDFAt μ t (γ t 0:ℂ) (m t (γ t 0)) = p :=
    ((hBranch t ht _ (hWin t ht)).2.2.2).symm.trans (hCenter t (Ioc_subset_Icc_self ht)).2
  have hΓ (t : ℝ) (ht : t ∈ S) :
      HasDerivWithinAt (fun u => γ u 0) (-(m t (γ t 0)).re) S t :=
    hasDerivWithinAt_spectralMeasureFreeCDFAt_quantile_time μ ht (fun _ hu => hu.1)
      hWin hBranchC (fun u hu e he => ⟨hPos u hu e he,(hBranch u hu e he).2.2.1⟩)
      (fun u hu => (hRank u hu).trans (hRank t ht).symm)
  have hρC : ContinuousOn (fun t => ρ t (γ t 0)) (Icc 0 T) := by
    apply continuousOn_Icc_zero_of_initial_limit hT
    · have hcΓ : ContinuousOn (fun t => γ t 0) S :=
        fun t ht => (hΓ t ht).continuousWithinAt
      have hPair : ContinuousOn (fun t : ℝ => (t,γ t 0)) S := continuous_id.continuousOn.prodMk hcΓ
      have hComplex : ContinuousOn (fun t => m t (γ t 0)) S :=
        hBranchC.comp' hPair (fun t ht => ⟨ht,hWin t ht⟩)
      exact ((Complex.continuous_im.comp_continuousOn hComplex).div_const Real.pi).congr
        (fun t ht => by simp only [ρ,ite_eq_right ht.1.ne',Function.comp_apply])
    · have h := hInitLimit (fun t => γ t 0) hCenterLimit'
      simp only [ρ,ite_eq_left rfl,hStart']
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := S) (a := (0 : ℝ))] with t ht
      simp only [ite_eq_right ht.1.ne']
  have hChange (t : ℝ) (ht : t ∈ Icc 0 T) :
      |ρ t (γ t 0)-ρ₀| ≤ (B/t₀)*t := by
    have h := abs_spectralMeasure_quantile_density_sub_initial_le μ (div_nonneg hL ht₀.le) hb
      (E := fun u => γ u 0) (ρ := fun u => ρ u (γ u 0))
      (fun u hu => hWin u (Ioo_subset_Ioc_self hu))
      (hBranchC.mono (fun _ h => ⟨Ioo_subset_Ioc_self h.1,h.2⟩))
      (fun u hu e he => ⟨hPos u (Ioo_subset_Ioc_self hu) e he,
        (hBranch u (Ioo_subset_Ioc_self hu) e he).2.2.1⟩)
      (fun u hu v hv => (hRank u (Ioo_subset_Ioc_self hu)).trans
        (hRank v (Ioo_subset_Ioc_self hv)).symm)
      hρC (fun u hu => by simp only [ρ,ite_eq_right hu.1.ne'])
      (fun u hu => by simpa only [ρ,ite_eq_right hu.1.ne'] using
        (hBranch u (Ioo_subset_Ioc_self hu) _ (hWin u (Ioo_subset_Ioc_self hu))).2.1)
      (fun u hu => hStable u (Ioo_subset_Ioc_self hu) _ (hWin u (Ioo_subset_Ioc_self hu))) ht
    simpa only [show D*(L/t₀)/b=B/t₀ by unfold B; ring,ρ,ite_eq_left rfl,hStart',hMatch] using h
  have hGrid (t : ℝ) (ht : t ∈ Icc 0 T) := by
    let V := Icc (γ t 0-R/2) (γ t 0+R/2)
    have hSub : V ⊆ I := by
      intro e he
      have h := (hCenter t ht).1
      exact ⟨by linarith only [he.1,h.1],by linarith only [he.2,h.2]⟩
    have hC' := hChart t ht
    have hZ : γ t 0 ∈ V := ⟨sub_le_self _ (half_pos hR).le,le_add_of_nonneg_right (half_pos hR).le⟩
    exact lsy_mixed_classical_flat_spacing_of_density_match hN (half_pos hR) hc hcρ
      hAB.1 hAB.2 hK hτ ht.1 hGap (ht.2.trans hShort) hClock hWindowRank (hMono t ht)
      (hC'.1.mono hSub) (hC'.2.1.mono hSub)
      (fun x hx y hy => hC'.2.2.1 x (hSub hx) y (hSub hy))
      (fun e he => hC'.2.2.2.1 e (hSub he))
      (fun e he => hC'.2.2.2.2 _ (hSub hZ) e (hSub he))
      (hCenter t ht).2 (hChange t ht)
  exact ⟨hStart',fun t ht => (hGrid t ht).1,fun t ht => (hGrid t ht).2⟩

end LevyProbe
