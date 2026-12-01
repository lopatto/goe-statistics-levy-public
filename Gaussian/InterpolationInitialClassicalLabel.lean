module

public import Gaussian.InterpolationInitialCDFDensity
public import Gaussian.InterpolationReferenceSupportBounds

/-! The original initial bulk predicate identifies the exact retained chart label.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- A finite classical quantile attains its prescribed rank if the
monotone distribution is continuous at that quantile. -/
theorem cdf_classicalSpectralLocation_of_continuousAt {F : ℝ → ℝ} {p : ℝ}
    (hMono : Monotone F) (hLower : BddBelow {x | p ≤ F x}) (hUpper : {x | p ≤ F x}.Nonempty)
    (hC : ContinuousAt F (classicalSpectralLocation F p)) : F (classicalSpectralLocation F p) = p := by
  let S := {x | p ≤ F x}
  let γ := classicalSpectralLocation F p
  apply le_antisymm
  · by_contra! h
    have hN : F ⁻¹' Ioi p ∈ 𝓝 γ := hC.preimage_mem_nhds (Ioi_mem_nhds h)
    obtain ⟨r,hr,hrF⟩ := Metric.mem_nhds_iff.mp hN
    have hR : γ-r/2 ∈ Metric.ball γ r := by
      rw [Metric.mem_ball,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos (half_pos hr)]
      linarith only [hr]
    have hRank : γ-r/2 ∈ S := (hrF hR : p < F (γ-r/2)).le
    have hInf : γ ≤ γ-r/2 := csInf_le hLower hRank
    linarith only [hInf,hr]
  · by_contra! h
    have hN : F ⁻¹' Iio p ∈ 𝓝 γ := hC.preimage_mem_nhds (Iio_mem_nhds h)
    obtain ⟨r,hr,hrF⟩ := Metric.mem_nhds_iff.mp hN
    have hR : γ+r/2 ∈ Metric.ball γ r := by
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos hr)]
      linarith only [hr]
    have hBelow : F (γ+r/2) < p := hrF hR
    have hInf : γ+r/2 ≤ γ := le_csInf hUpper fun x hx =>
      le_of_not_gt fun h => hBelow.not_ge (hx.trans (hMono h.le))
    linarith only [hInf,hr]

/-- The true initial quantile at an interior energy equals the interpolation
chart at its original label, with the same full-rank convention as A.8. -/
theorem interpolationReference_classicalLocation_eq_chart_of_initialBulk
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hMeas : Measurable ψ)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (v : Fin n → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hWin : J ⊆ Ioo (ψ lo) (ψ hi))
    {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hDer : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), HasDerivAt ψ (deriv ψ x) x ∧
      0 < deriv ψ x ∧ deriv ψ x ≤ L/(n : ℝ))
    (hLeft : ∀ E ∈ J, ∀ i < lo, v i < E) (hRight : ∀ E ∈ J, ∀ i > hi, E < v i)
    (hψ : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), |ψ x| ≤ R) (hv : ∀ j, |v j| ≤ R)
    (i : Fin n) (hp : 0 < (i : ℝ)+p) :
    let μ := interpolationReferenceMeasure p lo hi ψ v
    let γ := classicalSpectralLocation (fun e => μ.real (Iic e)) (((i : ℝ)+p)/(n : ℝ))
    γ ∈ J → i ∈ Ioo lo hi ∧ γ = ψ i := by
  intro μ γ hγ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hMeas v
  let N := (n : ℝ)
  let F := fun e => μ.real (Iic e)
  let rank := ((i : ℝ)+p)/N
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hRank : 0 < rank := div_pos hp hN
  have hRank₁ : rank ≤ 1 := by
    apply (div_le_one hN).2
    have h := Nat.succ_le_of_lt i.isLt
    have hc : (i : ℝ)+1 ≤ N := by
      simpa only [N,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one] using
        (Nat.cast_le.mpr h : ((i.val.succ : ℕ) : ℝ) ≤ (n : ℝ))
    exact (add_le_add_right hp₁ _).trans hc
  have hMono : Monotone F := fun _ _ hx => measureReal_mono (Iic_subset_Iic.mpr hx)
  have hSup := ae_abs_le_interpolationReferenceMeasure hp₀ hp₁ h.le hMeas v hR hψ hv
  have hLeftMass : F (-R-1) = 0 := by
    have hEq : Iic (-R-1) =ᵐ[μ] (∅ : Set ℝ) := by
      filter_upwards [hSup] with x hx
      have hLower := (abs_le.mp hx).1
      have hn : x ∉ Iic (-R-1) := by
        intro h
        have h' : x ≤ -R-1 := h
        linarith only [hLower,h']
      exact ⟨fun h => (hn h).elim,fun h => False.elim h⟩
    rw [show F (-R-1) = μ.real (Iic (-R-1)) from rfl,measureReal_congr hEq,measureReal_empty]
  have hRightMass : F R = 1 := by
    have hEq : Iic R =ᵐ[μ] (univ : Set ℝ) := by
      filter_upwards [hSup] with x hx
      have hUpper : x ∈ Iic R := (abs_le.mp hx).2
      exact ⟨fun _ => mem_univ x,fun _ => hUpper⟩
    rw [show F R = μ.real (Iic R) from rfl,measureReal_congr hEq,probReal_univ]
  have hBdd : BddBelow {x | rank ≤ F x} := by
    refine ⟨-R-1,fun x hx => le_of_not_gt fun h => hRank.not_ge ?_⟩
    have hr := hx.trans (hMono h.le)
    rwa [hLeftMass] at hr
  have hNon : {x | rank ≤ F x}.Nonempty := ⟨R,by change rank ≤ F R; rw [hRightMass]; exact hRank₁⟩
  have hPhys := interpolationReference_initialCDF_density_of_separation hp₀ hp₁ h hMeas hC hS v hJ
    hWin hL hDer hLeft hRight γ hγ
  have hMass : F γ = rank :=
    cdf_classicalSpectralLocation_of_continuousAt hMono hBdd hNon hPhys.2.2.2.continuousAt
  let hℝ : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h.le
  let a := classicalSpectralLocation (clampedCentralLabel lo hi hℝ ψ) γ
  have hA : a = (i : ℝ) := by
    have hF : F γ = (a+p)/N := hPhys.2.1
    have he : (a+p)/N = ((i : ℝ)+p)/N := hF.symm.trans hMass
    exact add_right_cancel ((div_left_inj₀ hN.ne').mp he)
  obtain ⟨ha,hEq⟩ := inverseCentralLabel_mem_and_eq hℝ hC hS (hWin hγ)
  change a ∈ Ioo (lo : ℝ) (hi : ℝ) at ha
  change ψ a = γ at hEq
  rw [hA] at ha hEq
  exact ⟨⟨by exact_mod_cast ha.1,by exact_mod_cast ha.2⟩,hEq.symm⟩

end LevyProbe
