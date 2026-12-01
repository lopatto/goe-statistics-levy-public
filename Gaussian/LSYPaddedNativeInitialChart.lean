module

public import Gaussian.LSYPaddedNativeRankWindow
public import Gaussian.LSYOriginalAffineInitialQuantiles
public import Gaussian.ClampedMixedQuantilePath

/-! Original arbitrary-center native inverse quantiles provide the common padded interpolation chart. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The original native hypotheses give genuine central cutoff windows at
the arbitrary deformed rank and at the GOE median. On the common relative
rank interval, their inverse quantiles agree with the conventions of LSY v4,
their center densities match, and the first three label derivatives are uniform. -/
theorem exists_eventually_lsy_padded_nativeInitialChart {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let c := min ((1/A)/Real.pi) (1/(2*Real.pi))
    let C := max (A/Real.pi) (1/Real.pi)
    let a := c/(32*C)
    ∃ B₁ B₂ : ℝ, 0 < c ∧ 0 < C ∧ 0 < a ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g t₀ : ℝ),
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      ((n+1:ℕ):ℝ)^δ*g ≤ t₀ → t₀ ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) → ∀ (_ht₀ : 0 < t₀) (ix iy : Fin (n+1)),
      iy.val = n/2 → freeClassicalLocation u t₀ ix = 0 →
      freeDensity u t₀ 0 = semicircleDensity 0 →
      let center : Bool → Fin (n+1) := fun b => if b then ix else iy
      let N := ((n+1:ℕ):ℝ)
      let p := if Even (n+1) then (1:ℝ) else 1/2
      ∃ k : ℕ, ∃ lo hi : Bool → Fin (n+1), ∃ f : Bool → ℝ → ℝ,
        c*N*G/32 ≤ (k:ℝ) ∧ (k:ℝ) ≤ c*N*G/16 ∧
        (∀ b, lo b < center b ∧ center b < hi b ∧
          (lo b:ℝ) = (center b:ℝ)-(k:ℝ) ∧ (hi b:ℝ) = (center b:ℝ)+(k:ℝ)) ∧
        dysonPaddedRank ix (lo true) = dysonPaddedRank iy (lo false) ∧
        dysonPaddedRank ix (hi true) = dysonPaddedRank iy (hi false) ∧
        (∀ b, Continuous (f b) ∧ f b (center b:ℝ) = 0) ∧
        (∀ i ∈ Icc (lo true) (hi true), f true i = freeClassicalLocation u t₀ i ∧ |f true i| ≤ G/16) ∧
        (∀ i ∈ Icc (lo false) (hi false), |f false i| ≤ G/16 ∧
          semicircleCumulativeMass (f false i) = ((i:ℝ)+p)/N) ∧
        ∀ α ∈ Icc (0:ℝ) 1,
          let Y (v : ℝ) := f false (v-(ix:ℝ)+(iy:ℝ))
          let ψ := affineSpectralPosition Y (fun v => f true v-Y v) α
          let S := Icc (lo true:ℝ) (hi true:ℝ)
          ψ (lo true:ℝ) ≤ -(a*G) ∧ a*G ≤ ψ (hi true:ℝ) ∧
          StrictMonoOn ψ S ∧
          (∀ v ∈ S, ∀ w ∈ S, |ψ v-ψ w| ≤ (1/(N*c))*|v-w|) ∧
          HasDerivAt ψ (N*semicircleDensity 0)⁻¹ (ix:ℝ) ∧
          ∀ v ∈ Ioo (lo true:ℝ) (hi true:ℝ),
            DifferentiableAt ℝ ψ v ∧ DifferentiableAt ℝ (deriv ψ) v ∧
            DifferentiableAt ℝ (deriv (deriv ψ)) v ∧
            deriv ψ v ∈ Icc (1/(N*C)) (1/(N*c)) ∧
            |deriv (deriv ψ) v| ≤ B₁/(N^2*t₀) ∧
            |deriv (deriv (deriv ψ)) v| ≤ B₂/(N^3*t₀^2) := by
  intro c C a
  let cc := 1/A
  let b := min 1 (cc/(A*(1+(4*A^2)^2)))
  let K₁ := max 1 (1/(b*Real.pi))
  let K₂ := max 1 (2/(cc*b^3*Real.pi))
  let B₁ := K₁/c^3
  let B₂ := (3*K₁^2+C*K₂)/c^5
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hC : 0 < C := (by positivity : 0 < A/Real.pi).trans_le (le_max_left _ _)
  have ha : 0 < a := by unfold a; positivity
  have hK₁ : 0 ≤ K₁ := zero_le_one.trans (le_max_left _ _)
  have hK₂ : 0 ≤ K₂ := zero_le_one.trans (le_max_left _ _)
  refine ⟨B₁,B₂,hc,hC,ha,by unfold B₁; positivity,by unfold B₂; positivity,?_⟩
  have hCast : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [eventually_lsy_padded_nativeRankWindow hδ hA,
    (hCast.eventually (eventually_lsy_original_affine_initial_quantiles hδ hA))] with n hRank hCh
  intro u G g t₀ hG hG₁ hg hReg hT₀ hT₁ hDiag ht₀ ix iy hIy hCenter hDensity center N p
  have hn : 0 < n+1 := Nat.succ_pos _
  have hN : 0 < N := Nat.cast_pos.mpr hn
  obtain ⟨k,lo,hi,hk,hK,hCut,hLo,hHi,hYr⟩ :=
    hRank u G g t₀ hG hG₁ hg hReg hT₀ hT₁ hDiag ht₀ ix iy hIy hCenter
  let F (E : ℝ) := freeBranchCDF (eigenvalue u) ht₀ (E:ℂ)
  let q := N/2-(ix:ℝ)
  let XX := classicalSpectralLabel F N p
  let YY := classicalSpectralLabel semicircleCumulativeMass N q
  let φ := fun α => affineSpectralPosition XX (fun v => YY v-XX v) α
  let J := Ioo ((ix:ℝ)-N*(c*(G/4))) ((ix:ℝ)+N*(c*(G/4)))
  let S := Icc (lo true:ℝ) (hi true:ℝ)
  have hCh := hCh hn u G g t₀ hG hG₁ hg (regularAt_height_one_of_ten hReg) hT₀ hT₁ hDiag
    ht₀ ix hCenter hDensity
  change (∀ x ∈ J, XX x ∈ Ioo (-G/4) (G/4) ∧ YY x ∈ Ioo (-G/4) (G/4)) ∧
    (∀ α, φ α ix = 0 ∧ HasDerivAt (φ α) (N*semicircleDensity 0)⁻¹ ix) ∧
    (∀ α ∈ Icc (0:ℝ) 1, ∀ v ∈ J,
      DifferentiableAt ℝ (φ α) v ∧ DifferentiableAt ℝ (deriv (φ α)) v ∧
      DifferentiableAt ℝ (deriv (deriv (φ α))) v ∧
      deriv (φ α) v ∈ Icc (1/(N*C)) (1/(N*c)) ∧
      |deriv (deriv (φ α)) v| ≤ B₁/(N^2*t₀) ∧
      |deriv (deriv (deriv (φ α))) v| ≤ B₂/(N^3*t₀^2)) ∧
    (∀ α ∈ Icc (0:ℝ) 1, ∀ L H : ℝ, Icc L H ⊆ J →
      ContinuousOn (φ α) (Icc L H) ∧ StrictMonoOn (φ α) (Icc L H) ∧
      ∀ v ∈ Icc L H, ∀ w ∈ Icc L H, |φ α v-φ α w| ≤ (1/(N*c))*|v-w|) at hCh
  have hLoX : (lo true:ℝ) = (ix:ℝ)-(k:ℝ) := (hCut true).2.2.1
  have hHiX : (hi true:ℝ) = (ix:ℝ)+(k:ℝ) := (hCut true).2.2.2
  have hLoY : (lo false:ℝ) = (iy:ℝ)-(k:ℝ) := (hCut false).2.2.1
  have hHiY : (hi false:ℝ) = (iy:ℝ)+(k:ℝ) := (hCut false).2.2.2
  have hS : (lo true:ℝ) ≤ (hi true:ℝ) := by
    exact_mod_cast ((hCut true).1.trans (hCut true).2.1).le
  have hi₀ : (ix:ℝ) ∈ Ioo (lo true:ℝ) (hi true:ℝ) := by
    exact ⟨by exact_mod_cast (hCut true).1,by exact_mod_cast (hCut true).2.1⟩
  have hRhs : (k:ℝ) < N*(c*(G/4)) := hK.trans_lt (by
    have h := mul_pos (mul_pos hc hN) hG
    linarith only [h])
  have hSJ : S ⊆ J := by
    intro v hv
    have hL := hv.1
    have hH := hv.2
    rw [hLoX] at hL
    rw [hHiX] at hH
    exact ⟨by linarith only [hL,hRhs],by linarith only [hH,hRhs]⟩
  have hYmap : MapsTo (fun v => v-(iy:ℝ)+(ix:ℝ))
      (Icc (lo false:ℝ) (hi false:ℝ)) S := by
    intro v hv
    have hL := hv.1
    have hH := hv.2
    rw [hLoY] at hL
    rw [hHiY] at hH
    exact ⟨by rw [hLoX]; linarith only [hL],by rw [hHiX]; linarith only [hH]⟩
  have hF₀ : φ 0 = XX := by funext v; simp [φ,affineSpectralPosition]
  have hF₁ : φ 1 = YY := by funext v; simp [φ,affineSpectralPosition]
  have hX := hCh.2.2.2 0 (left_mem_Icc.2 zero_le_one) _ _ hSJ
  have hY := hCh.2.2.2 1 (right_mem_Icc.2 zero_le_one) _ _ hSJ
  rw [hF₀] at hX
  rw [hF₁] at hY
  let X := clampedCentralLabel (lo true:ℝ) (hi true:ℝ) hS XX
  let Y' := clampedCentralLabel (lo true:ℝ) (hi true:ℝ) hS YY
  let Y (v : ℝ) := Y' (v-(iy:ℝ)+(ix:ℝ))
  let f (b : Bool) := if b then X else Y
  have hCX : Continuous X := continuous_clampedCentralLabel hS hX.1
  have hCY' : Continuous Y' := continuous_clampedCentralLabel hS hY.1
  have hCY : Continuous Y := hCY'.comp ((continuous_id.sub continuous_const).add continuous_const)
  have hXEq : EqOn X XX S := fun v hv => clampedCentralLabel_eq_of_mem hS XX hv
  have hYEq : EqOn Y' YY S := fun v hv => clampedCentralLabel_eq_of_mem hS YY hv
  have hX₀ : X ix = 0 := by rw [hXEq (Ioo_subset_Icc_self hi₀),← hF₀]; exact (hCh.2.1 0).1
  have hY₀ : Y' ix = 0 := by rw [hYEq (Ioo_subset_Icc_self hi₀),← hF₁]; exact (hCh.2.1 1).1
  have hAbs (v : ℝ) (hv : v ∈ S) : |v-(ix:ℝ)| ≤ (k:ℝ) := by
    have hL := hv.1
    have hH := hv.2
    rw [hLoX] at hL
    rw [hHiX] at hH
    exact abs_le.2 ⟨by linarith only [hL],by linarith only [hH]⟩
  have hDist {Ψ : ℝ → ℝ} (hZero : Ψ ix = 0)
      (hLip : ∀ x ∈ S, ∀ y ∈ S, |Ψ x-Ψ y| ≤ (1/(N*c))*|x-y|) (v : ℝ) (hv : v ∈ S) :
      |Ψ v| ≤ G/16 := by
    have h := hLip v hv ix (Ioo_subset_Icc_self hi₀)
    rw [hZero,sub_zero] at h
    refine h.trans ((mul_le_mul_of_nonneg_left ((hAbs v hv).trans hK) (by positivity)).trans_eq ?_)
    rw [one_div,show c*N*G/16 = (N*c)*(G/16) by ring]
    exact inv_mul_cancel_left₀ (mul_pos hN hc).ne' _
  refine ⟨k,lo,hi,f,hk,hK,hCut,hLo,hHi,?_,?_,?_,?_⟩
  · intro b
    cases b
    · refine ⟨hCY,?_⟩
      change Y' ((iy:ℝ)-(iy:ℝ)+(ix:ℝ)) = _
      rw [sub_self,zero_add,hY₀]
    · exact ⟨hCX,hX₀⟩
  · intro i hi'
    have hh : (i:ℝ) ∈ S := ⟨by exact_mod_cast hi'.1,by exact_mod_cast hi'.2⟩
    change X i = _ ∧ |X i| ≤ _
    rw [hXEq hh]
    exact ⟨(freeClassicalLocation_eq_classicalSpectralLabel hn u ht₀ i).symm,
      hDist (hXEq (Ioo_subset_Icc_self hi₀) ▸ hX₀) hX.2.2 _ hh⟩
  · intro i hi'
    have hh := hYmap (show (i:ℝ) ∈ Icc (lo false:ℝ) (hi false:ℝ) from
      ⟨by exact_mod_cast hi'.1,by exact_mod_cast hi'.2⟩)
    let v := (i:ℝ)-(iy:ℝ)+(ix:ℝ)
    change |Y' v| ≤ _ ∧ semicircleCumulativeMass (Y' v) = _
    rw [hYEq hh]
    refine ⟨hDist (hYEq (Ioo_subset_Icc_self hi₀) ▸ hY₀) hY.2.2 _ hh,?_⟩
    have hCDF₀ : semicircleCumulativeMass 0 = ((ix:ℝ)+q)/N := by
      rw [semicircleCumulativeMass_zero]
      unfold q
      field_simp
      ring
    have hLow (E : ℝ) (hE : E ∈ Icc (-(G/4)) (G/4)) : c ≤ semicircleDensity E := by
      have h : |E| ≤ 1 := abs_le.2 ⟨by linarith only [hE.1,hG₁],by linarith only [hE.2,hG₁]⟩
      exact (min_le_right _ _).trans (semicircleDensity_lower_of_abs_le_one h)
    have hV := (hAbs v hh).trans_lt hRhs
    have h := classicalSpectralLabel_mem_of_center_density_floor continuous_semicircleCumulativeMass
      monotone_semicircleCumulativeMass hN (by positivity : 0 < G/4) hc hCDF₀
      (fun _ _ => hasDerivAt_semicircleCumulativeMass _)
      (fun E hE => hLow E (by simpa only [zero_sub,zero_add] using hE)) hV
    have hP : (iy:ℝ)+p = N/2 := by
      have h' := (div_eq_iff hN.ne').1 hYr
      linarith only [h']
    have hVq : v+q = (i:ℝ)+p := by unfold v q; linarith only [hP]
    exact h.2.1.trans (by rw [hVq])
  · intro α hα Yₐ ψ Sₐ
    have hα' : 1-α ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.2 hα.2,sub_le_self _ hα.1⟩
    obtain ⟨hCont,hStrict,hLip⟩ := hCh.2.2.2 (1-α) hα' _ _ hSJ
    have hDeriv (v : ℝ) (hv : v ∈ Ioo (lo true:ℝ) (hi true:ℝ)) :=
      hCh.2.2.1 (1-α) hα' v (hSJ (Ioo_subset_Icc_self hv))
    have hEq : ψ = clampedCentralLabel (lo true:ℝ) (hi true:ℝ) hS (φ (1-α)) := by
      funext v
      unfold ψ Yₐ f Y Y' X clampedCentralLabel φ affineSpectralPosition
      simp only [ite_true,ite_false,Bool.false_eq_true]
      rw [show v-(ix:ℝ)+(iy:ℝ)-(iy:ℝ)+(ix:ℝ) = v by ring]
      ring
    have hB := clampedCentralLabel_preserves_chart hS hCont hStrict hLip hDeriv
    have hEqLocal : EqOn ψ (φ (1-α)) S := by
      rw [hEq]
      exact fun v hv => clampedCentralLabel_eq_of_mem hS _ hv
    have hD₀ : HasDerivAt ψ (N*semicircleDensity 0)⁻¹ (ix:ℝ) :=
      ((hCh.2.1 (1-α)).2).congr_of_eventuallyEq
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hi₀) fun v hv => hEqLocal (Ioo_subset_Icc_self hv))
    have h₀ : φ (1-α) (ix:ℝ)=0 := (hCh.2.1 (1-α)).1
    have hFdiff : DifferentiableOn ℝ (φ (1-α)) (interior S) := by
      rw [show S = Icc (lo true:ℝ) (hi true:ℝ) from rfl,interior_Icc]
      exact fun x hx => (hDeriv x hx).1.differentiableWithinAt
    have hLower := (convex_Icc (lo true:ℝ) (hi true:ℝ)).mul_sub_le_image_sub_of_le_deriv hCont hFdiff
      (fun v hv => (hDeriv v (by rwa [interior_Icc] at hv)).2.2.2.1.1)
    have hl : (lo true:ℝ) ∈ S := left_mem_Icc.2 hS
    have hh : (hi true:ℝ) ∈ S := right_mem_Icc.2 hS
    have hiC : (ix:ℝ) ∈ S := Ioo_subset_Icc_self hi₀
    have hL := hLower _ hl _ hiC hi₀.1.le
    have hR := hLower _ hiC _ hh hi₀.2.le
    have hDiffL : (ix:ℝ)-(lo true:ℝ) = (k:ℝ) := by rw [hLoX]; ring
    have hDiffR : (hi true:ℝ)-(ix:ℝ) = (k:ℝ) := by rw [hHiX]; ring
    rw [h₀,hDiffL] at hL
    rw [h₀,hDiffR] at hR
    have hSmall : a*G ≤ (1/(N*C))*(k:ℝ) := by
      refine ((le_of_eq ?_).trans
        (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 1/(N*C))))
      have haEq : (32*C)*a = c := by
        unfold a
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : (32:ℝ)*C ≠ 0)]
      have he : c*N*G/32 = (N*C)*(a*G) := by
        calc
          _ = ((32*C)*a)*N*G/32 := by rw [haEq]
          _ = _ := by ring
      rw [he,one_div,inv_mul_cancel_left₀ (mul_pos hN hC).ne']
    refine ⟨?_,?_,?_,?_,hD₀,?_⟩
    · rw [hEqLocal hl]
      linarith only [hL,hSmall]
    · rw [hEqLocal hh]
      linarith only [hR,hSmall]
    · rw [hEq]
      exact hB.2.2.1
    · rw [hEq]
      exact hB.2.2.2.1
    · rw [hEq]
      exact hB.2.2.2.2

end LevyProbe
