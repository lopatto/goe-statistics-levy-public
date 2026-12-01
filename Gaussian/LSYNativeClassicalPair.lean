module

public import Gaussian.LSYPaddedNativeChartProvenance
public import Gaussian.GOEShiftDensityLaws
public import Gaussian.SemicircleCumulativeSymmetry
public import Gaussian.ClassicalQuantileInverse
public import Gaussian.NativeInitialRankBracketing

/-! The actual deformed and GOE reference arrays on the retained native block. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

private theorem classicalSpectralLocation_monoOn_of_unit_endpoints {F : ℝ → ℝ}
    (hF : Monotone F) {a b : ℝ} (ha : F a = 0) (hb : F b = 1) :
    MonotoneOn (classicalSpectralLocation F) (Ioc 0 1) := by
  intro p hp q hq hpq
  unfold classicalSpectralLocation
  apply csInf_le_csInf
  · refine ⟨a,?_⟩
    intro v hv
    by_contra! h
    have h₀ : F v ≤ F a := hF h.le
    rw [ha] at h₀
    exact hp.1.not_ge (hv.trans h₀)
  · refine ⟨b,?_⟩
    change q ≤ F b
    rw [hb]
    exact hq.2
  · exact fun v hv => hpq.trans hv

private theorem lsy_classicalRank_mem_unit {n : ℕ} (i : Fin n) :
    ((i:ℝ)+(if Even n then (1:ℝ) else 1/2))/(n:ℝ) ∈ Ioc 0 1 := by
  let p := if Even n then (1:ℝ) else 1/2
  have hp : p ∈ Ioc (0:ℝ) 1 := by unfold p; split <;> norm_num
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hi : (i:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  exact ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hp.1) hN,
    (div_le_one hN).2 ((add_le_add_right hp.2 (i:ℝ)).trans hi)⟩

private theorem semicircleDensity_eq_zero_of_two_le_abs' {x : ℝ} (hx : 2 ≤ |x|) :
    semicircleDensity x = 0 := by
  have hSq : 4 ≤ x^2 := by
    have hPow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 2
    simpa only [sq_abs,show (2:ℝ)^2=4 by norm_num] using hPow
  rw [semicircleDensity,max_eq_right (sub_nonpos.mpr hSq),Real.sqrt_zero,zero_div]

private theorem semicircleCumulativeMass_unit_endpoints :
    semicircleCumulativeMass (-2) = 0 ∧ semicircleCumulativeMass 2 = 1 := by
  constructor
  · unfold semicircleCumulativeMass
    apply integral_eq_zero_of_ae
    apply ae_restrict_of_forall_mem measurableSet_Iic
    intro x hx
    apply semicircleDensity_eq_zero_of_two_le_abs'
    change x ≤ -2 at hx
    exact (show 2 ≤ -x by linarith only [hx]).trans (neg_le_abs x)
  · unfold semicircleCumulativeMass
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero ?_,integral_semicircleDensity_eq_one]
    intro x hx
    exact semicircleDensity_eq_zero_of_two_le_abs' ((lt_of_not_ge hx).le.trans (le_abs_self x))

/-- The standard GOE quantile with the original zero-based rank offset in
both dimensions, including the right edge in even dimension. -/
def lsyGOEClassicalLocation {n : ℕ} (i : Fin n) : ℝ :=
  classicalSpectralLocation semicircleCumulativeMass (((i:ℝ)+(if Even n then (1:ℝ) else 1/2))/(n:ℝ))

/-- The global GOE reference array is ordered. -/
theorem monotone_lsyGOEClassicalLocation (n : ℕ) : Monotone (@lsyGOEClassicalLocation n) := by
  intro i j hij
  unfold lsyGOEClassicalLocation
  have hij' : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
  exact (classicalSpectralLocation_monoOn_of_unit_endpoints monotone_semicircleCumulativeMass
    semicircleCumulativeMass_unit_endpoints.1 semicircleCumulativeMass_unit_endpoints.2)
    (lsy_classicalRank_mem_unit i) (lsy_classicalRank_mem_unit j)
    (div_le_div_of_nonneg_right (add_le_add_left hij' _) (Nat.cast_nonneg _))

private theorem strictMonoOn_semicircleCumulativeMass_bulk :
    StrictMonoOn semicircleCumulativeMass (Ioo (-2:ℝ) 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) continuous_semicircleCumulativeMass.continuousOn
  intro E hE
  rw [isOpen_Ioo.interior_eq] at hE
  rw [(hasDerivAt_semicircleCumulativeMass E).deriv]
  exact semicircleDensity_pos_of_abs_lt_two (abs_lt.mpr hE)

/-- The semicircle threshold quantile is odd under complementary ranks in
the open unit interval. -/
theorem semicircleClassicalLocation_complement {p : ℝ} (hp : p ∈ Ioo 0 1) :
    classicalSpectralLocation semicircleCumulativeMass (1-p) =
      -(classicalSpectralLocation semicircleCumulativeMass p) := by
  have hEnds := semicircleCumulativeMass_unit_endpoints
  have hr : p ∈ Icc (semicircleCumulativeMass (-2)) (semicircleCumulativeMass 2) := by
    rw [hEnds.1,hEnds.2]
    exact ⟨hp.1.le,hp.2.le⟩
  obtain ⟨x,hx,hF⟩ := intermediate_value_Icc (by norm_num : (-2:ℝ)≤2)
    continuous_semicircleCumulativeMass.continuousOn hr
  have hX : x ∈ Ioo (-2:ℝ) 2 := by
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
    · intro he
      rw [← he,hEnds.1] at hF
      exact hp.1.ne' hF.symm
    · intro he
      rw [he,hEnds.2] at hF
      exact hp.2.ne hF.symm
  have hNeg : -x ∈ Ioo (-2:ℝ) 2 := ⟨by linarith only [hX.2],by linarith only [hX.1]⟩
  have hFc : semicircleCumulativeMass (-x) = 1-p := by rw [semicircleCumulativeMass_neg,hF]
  calc
    _ = -x := by
      rw [← hFc]
      exact classicalSpectralLocation_cdf_of_strictMonoOn monotone_semicircleCumulativeMass
        strictMonoOn_semicircleCumulativeMass_bulk hNeg
    _ = _ := by
      rw [← hF,classicalSpectralLocation_cdf_of_strictMonoOn monotone_semicircleCumulativeMass
        strictMonoOn_semicircleCumulativeMass_bulk hX]

/-- The right endpoint rank is the semicircle edge itself. -/
theorem semicircleClassicalLocation_one :
    classicalSpectralLocation semicircleCumulativeMass 1 = 2 := by
  have hOne := semicircleCumulativeMass_unit_endpoints.2
  unfold classicalSpectralLocation
  rw [show {x : ℝ | 1 ≤ semicircleCumulativeMass x} = Ici 2 from ?_,csInf_Ici]
  ext x
  constructor
  · intro hx
    change 2 ≤ x
    by_contra! h
    have hLower : (-2:ℝ) < 2 := by norm_num
    obtain ⟨y,hy₁,hy₂⟩ := exists_between ((max_lt_iff).2 ⟨h,hLower⟩)
    obtain ⟨z,hz₁,hz₂⟩ := exists_between hy₂
    have hy : y ∈ Ioo (-2:ℝ) 2 := ⟨(le_max_right _ _).trans_lt hy₁,hy₂⟩
    have hz : z ∈ Ioo (-2:ℝ) 2 := ⟨hy.1.trans hz₁,hz₂⟩
    have hXY := monotone_semicircleCumulativeMass ((le_max_left _ _).trans hy₁.le)
    have hYZ := strictMonoOn_semicircleCumulativeMass_bulk hy hz hz₁
    have hZ : semicircleCumulativeMass z ≤ 1 := by rw [← hOne]; exact monotone_semicircleCumulativeMass hz₂.le
    exact (not_lt_of_ge hx) ((hXY.trans_lt hYZ).trans_le hZ)
  · intro hx
    change 1 ≤ semicircleCumulativeMass x
    rw [← hOne]
    exact monotone_semicircleCumulativeMass hx

/-- In the actual bulk a cumulative-mass identity identifies the same
native GOE reference coordinate. -/
theorem lsyGOEClassicalLocation_eq_of_bulk_rank {n : ℕ} (i : Fin n) {x : ℝ}
    (hx : x ∈ Ioo (-2:ℝ) 2)
    (hRank : semicircleCumulativeMass x = ((i:ℝ)+(if Even n then (1:ℝ) else 1/2))/(n:ℝ)) :
    lsyGOEClassicalLocation i = x := by
  unfold lsyGOEClassicalLocation
  rw [← hRank]
  exact classicalSpectralLocation_cdf_of_strictMonoOn monotone_semicircleCumulativeMass
    strictMonoOn_semicircleCumulativeMass_bulk hx

/-- The full finite-data free classical spectrum is monotone in its
retained-rank convention, including the rightmost rank. -/
theorem monotone_freeClassicalLocation_positive_time {n : ℕ} (u : UpperEntries n) {s : ℝ}
    (hs : 0 < s) : Monotone (freeClassicalLocation u s) := by
  intro i j hij
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  let _ : Nonempty (Fin n) := ⟨i⟩
  let v := eigenvalue u
  let F (E : ℝ) := freeBranchCDF v hs (E:ℂ)
  obtain ⟨lo,hlo⟩ := (Set.finite_range v).bddBelow
  obtain ⟨hi,hhi⟩ := (Set.finite_range v).bddAbove
  let a := lo-2*Real.sqrt s-1
  let b := hi+2*Real.sqrt s+1
  have ha : F a = 0 := freeBranchCDF_eq_zero_of_far_left v hs a fun j => by
    have h := hlo (Set.mem_range_self j)
    change lo ≤ v j at h
    unfold a
    linarith only [h]
  have hb : F b = 1 := freeBranchCDF_eq_one_of_far_right v hs b fun j => by
    have h := hhi (Set.mem_range_self j)
    change v j ≤ hi at h
    unfold b
    linarith only [h]
  have hMono : MonotoneOn (classicalSpectralLocation F) (Ioc 0 1) :=
    classicalSpectralLocation_monoOn_of_unit_endpoints (monotone_freeBranchCDF v hs) ha hb
  have hEq : F = (fun E => ∫ b in Iic E, freeDensity u s b) :=
    funext (freeBranchCDF_eq_integral_Iic_freeDensity hn u hs)
  rw [hEq] at hMono
  have hij' : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
  exact hMono (lsy_classicalRank_mem_unit i) (lsy_classicalRank_mem_unit j)
    (div_le_div_of_nonneg_right (add_le_add_left hij' _) (Nat.cast_nonneg _))

/-- The selected pure charts agree with the actual two global native
reference spectra at each retained rank of their common interval. -/
theorem LSYPaddedNativeChartProvenance.exists_retained_values {n : ℕ}
    {u : UpperEntries (n+1)} {s G : ℝ} {center : Bool → Fin (n+1)}
    {lo hi : Fin (2*n+1)} {X Y : ℝ → ℝ} (hChart : LSYPaddedNativeChartProvenance u s G center lo hi X Y)
    (hG : G ≤ 1) :
    ∃ l h : Bool → Fin (n+1),
      (∀ b, lo = dysonPaddedRank (center b) (l b) ∧ hi = dysonPaddedRank (center b) (h b)) ∧
      (∀ j ∈ Icc (l true) (h true), X (dysonPaddedRank (center true) j) =
        dysonPaddedEnergyScale n*freeClassicalLocation u s j) ∧
      (∀ j ∈ Icc (l false) (h false), Y (dysonPaddedRank (center false) j) =
        dysonPaddedEnergyScale n*lsyGOEClassicalLocation j) := by
  obtain ⟨l,h,f,hAlign,hX,hY,hFX,hFY⟩ := hChart
  refine ⟨l,h,hAlign,?_,?_⟩
  · intro j hj
    rw [hX,dysonPaddedLabel_apply_embedded,(hFX j hj).1]
  · intro j hj
    have hAbs : |f false j| < 2 := (hFY j hj).1.trans_lt (by linarith only [hG])
    have hExact := lsyGOEClassicalLocation_eq_of_bulk_rank j (abs_lt.mp hAbs) (hFY j hj).2
    rw [hY,dysonPaddedLabel_apply_embedded,hExact]

end LevyProbe
