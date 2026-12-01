module

public import Gaussian.EmpiricalCauchyCDF
public import Gaussian.FreeSpectralCDF
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Vertical comparison of the empirical and free cumulative distributions. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

private theorem abs_sub_le_sub_of_hasDerivAt {a b : ℝ} (hab : a ≤ b)
    {f g df dg : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hdf : ∀ t ∈ Ioo a b, HasDerivAt f (df t) t)
    (hdg : ∀ t ∈ Ioo a b, HasDerivAt g (dg t) t)
    (hbound : ∀ t ∈ Ioo a b, |df t| ≤ dg t) :
    |f b-f a| ≤ g b-g a := by
  have hplus : MonotoneOn (fun t => g t+f t) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hg.add hf)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hdg t ht).add (hdf t ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [((hdg t ht).add (hdf t ht)).deriv]
      linarith only [(abs_le.mp (hbound t ht)).1]
  have hminus : MonotoneOn (fun t => g t-f t) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hg.sub hf)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hdg t ht).sub (hdf t ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [((hdg t ht).sub (hdf t ht)).deriv]
      linarith only [(abs_le.mp (hbound t ht)).2]
  exact abs_le.mpr
    ⟨by linarith only [hplus ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab],
     by linarith only [hminus ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab]⟩

/-- Integrating a vertical real trace discrepancy gains only a logarithm
between the two heights. -/
theorem abs_sub_cauchySpectralCDF_sub_freeBranchCDF_le_log {n : ℕ} (hn : 0 < n)
    (u x : UpperEntries n) {s : ℝ} (hs : 0 < s) (E : ℝ) {a b B : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (htrace : ∀ t ∈ Icc a b, ‖traceResolvent x E t-freeStieltjes u s E t‖ ≤ B/t) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let f := fun t : ℝ => cauchySpectralCDF (eigenvalue x) E t -
      freeBranchCDF (eigenvalue u) hs ((E : ℂ)+(t : ℂ)*Complex.I)
    |f b-f a| ≤ (B/Real.pi)*Real.log (b/a) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro f
  let df := fun t : ℝ => (traceResolvent x E t-freeStieltjes u s E t).re/Real.pi
  let g := fun t : ℝ => (B/Real.pi)*Real.log t
  have hdf (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt f (df t) t := by
    have ht' := ha.trans_le ht.1
    have hF := hasDerivAt_freeBranchCDF_height (eigenvalue u) hs E ht'
    dsimp only at hF
    rw [stieltjesVector_freeBranchPoint_eq_freeStieltjes hn u hs ht'] at hF
    unfold f df
    rw [Complex.sub_re, sub_div]
    exact (hasDerivAt_cauchySpectralCDF_eigenvalue x E ht').sub hF
  have hdg (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt g ((B/Real.pi)/t) t := by
    have ht' := ha.trans_le ht.1
    simpa only [g,div_eq_mul_inv,one_mul] using
      (Real.hasDerivAt_log ht'.ne').const_mul (B/Real.pi)
  have hbound (t : ℝ) (ht : t ∈ Ioo a b) : |df t| ≤ (B/Real.pi)/t := by
    unfold df
    rw [abs_div,abs_of_pos Real.pi_pos]
    refine ((div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) Real.pi_pos.le).trans
      (div_le_div_of_nonneg_right (htrace t (Ioo_subset_Icc_self ht)) Real.pi_pos.le)).trans_eq ?_
    ring
  have h := abs_sub_le_sub_of_hasDerivAt hab
    (fun t ht => (hdf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hdf t (Ioo_subset_Icc_self ht))
    (fun t ht => hdg t (Ioo_subset_Icc_self ht)) hbound
  refine h.trans_eq ?_
  simp only [g, Real.log_div (ha.trans_le hab).ne' ha.ne',mul_sub]

/-- The free Cauchy smoothing error up to height `a` uses only the local
bound on its physical transform. -/
theorem abs_freeBranchCDF_height_sub_boundary_le {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {s : ℝ} (hs : 0 < s) (E : ℝ) {a C : ℝ}
    (ha : 0 < a) (hfree : ∀ t ∈ Ioc 0 a, ‖freeStieltjes u s E t‖ ≤ C) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    |freeBranchCDF (eigenvalue u) hs ((E : ℂ)+(a : ℂ)*Complex.I) -
      freeBranchCDF (eigenvalue u) hs (E : ℂ)| ≤ a*C/Real.pi := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f := fun t : ℝ => freeBranchCDF (eigenvalue u) hs ((E : ℂ)+(t : ℂ)*Complex.I)
  let df := fun t : ℝ => (freeStieltjes u s E t).re/Real.pi
  let g := fun t : ℝ => (C/Real.pi)*t
  have hf : Continuous f := (continuous_freeBranchCDF (eigenvalue u) hs).comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hdf (t : ℝ) (ht : t ∈ Ioo 0 a) : HasDerivAt f (df t) t := by
    have hF := hasDerivAt_freeBranchCDF_height (eigenvalue u) hs E ht.1
    dsimp only at hF
    rwa [stieltjesVector_freeBranchPoint_eq_freeStieltjes hn u hs ht.1] at hF
  have hdg (t : ℝ) (_ht : t ∈ Ioo 0 a) : HasDerivAt g (C/Real.pi) t := by
    simpa only [g,id_eq,mul_one] using (hasDerivAt_id t).const_mul (C/Real.pi)
  have hbound (t : ℝ) (ht : t ∈ Ioo 0 a) : |df t| ≤ C/Real.pi := by
    unfold df
    rw [abs_div,abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
      (hfree t ⟨ht.1,ht.2.le⟩)) Real.pi_pos.le
  have h := abs_sub_le_sub_of_hasDerivAt ha.le hf.continuousOn
    (continuous_const.mul continuous_id).continuousOn hdf hdg hbound
  change |f a-f 0| ≤ g a-g 0 at h
  simpa only [f,g,Complex.ofReal_zero,zero_mul,add_zero,mul_zero,sub_zero,
    show C/Real.pi*a = a*C/Real.pi by ring] using h

/-- Native vertical trace control compares the counting functions up to
their shared discrepancy at the upper reference height. -/
theorem abs_empiricalSpectralCDF_sub_freeBranchCDF_sub_upperDiff_le {n : ℕ} (hn : 0 < n)
    (u x : UpperEntries n) {s : ℝ} (hs : 0 < s) (E : ℝ) {η H A B C : ℝ}
    (hη : 0 < η) (hH : 2*η ≤ H) (hB : 0 ≤ B)
    (him : (traceResolvent x E η).im ≤ A)
    (htrace : ∀ t ∈ Icc η H, ‖traceResolvent x E t-freeStieltjes u s E t‖ ≤ B/t)
    (hfree : ∀ t ∈ Ioc 0 (2*η), ‖freeStieltjes u s E t‖ ≤ C) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    |empiricalSpectralCDF (ascendingGOEEigenvalue x) E -
      freeBranchCDF (eigenvalue u) hs (E : ℂ) -
      (cauchySpectralCDF (eigenvalue x) E H -
        freeBranchCDF (eigenvalue u) hs ((E : ℂ)+(H : ℂ)*Complex.I))| ≤
      4*η*A+3*(B/Real.pi)*Real.log (H/η)+4*η*C/Real.pi := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f := cauchySpectralCDF (eigenvalue x) E
  let g := fun t : ℝ => freeBranchCDF (eigenvalue u) hs ((E : ℂ)+(t : ℂ)*Complex.I)
  let d := fun t => f t-g t
  have h₁ : η ≤ 2*η := by linarith
  have hℓ (a : ℝ) (ha : a ∈ Icc η H) :
      |d a-d H| ≤ (B/Real.pi)*Real.log (H/η) := by
    have ha' := hη.trans_le ha.1
    have h := abs_sub_cauchySpectralCDF_sub_freeBranchCDF_le_log hn u x hs E ha' ha.2
      (fun t ht => htrace t ⟨ha.1.trans ht.1,ht.2⟩)
    have hLog : Real.log (H/a) ≤ Real.log (H/η) :=
      Real.log_le_log (div_pos (ha'.trans_le ha.2) ha')
        (div_le_div_of_nonneg_left (ha'.trans_le ha.2).le hη ha.1)
    rw [abs_sub_comm]
    exact h.trans (mul_le_mul_of_nonneg_left hLog (div_nonneg hB Real.pi_pos.le))
  have hEmp := abs_twoHeightCauchySpectralCDF_sub_empirical_le hn x E hη
  have hAt₀ : g 0 = freeBranchCDF (eigenvalue u) hs (E : ℂ) := by simp [g]
  have hFree (a : ℝ) (ha : 0 < a) (ha' : a ≤ 2*η) :
      |g a-g 0| ≤ a*C/Real.pi := by
    rw [hAt₀]
    exact abs_freeBranchCDF_height_sub_boundary_le hn u hs E ha
      (fun t ht => hfree t ⟨ht.1,ht.2.trans ha'⟩)
  have hsplit (p q r w : ℝ) :
      |p-w| ≤ |p-q|+|q-r|+|r-w| := by
    exact (abs_sub_le p r w).trans (add_le_add (abs_sub_le p q r) le_rfl)
  let e := empiricalSpectralCDF (ascendingGOEEigenvalue x) E
  have hTri := hsplit (e-d H) (2*f η-f (2*η)-d H) (2*g η-g (2*η)) (g 0)
  have hF : |(2*g η-g (2*η))-g 0| ≤ 4*η*C/Real.pi := by
    rw [show 2*g η-g (2*η)-g 0 = 2*(g η-g 0)-(g (2*η)-g 0) by ring]
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero,zero_sub,abs_neg,abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    calc
      _ ≤ 2*(η*C/Real.pi)+(2*η)*C/Real.pi :=
        add_le_add (mul_le_mul_of_nonneg_left (hFree η hη h₁) (by norm_num))
          (hFree (2*η) (by positivity) le_rfl)
      _ = _ := by ring
  have hFG : |(2*f η-f (2*η)-d H)-(2*g η-g (2*η))| ≤
      3*(B/Real.pi)*Real.log (H/η) := by
    rw [show (2*f η-f (2*η)-d H)-(2*g η-g (2*η))=
      2*(d η-d H)-(d (2*η)-d H) by unfold d; ring]
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero,zero_sub,abs_neg,abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    linarith only [hℓ η ⟨le_rfl,h₁.trans hH⟩,hℓ (2*η) ⟨h₁,hH⟩]
  have hEmp' : |(e-d H)-(2*f η-f (2*η)-d H)| ≤ 4*η*A := by
    rw [show (e-d H)-(2*f η-f (2*η)-d H) = e-(2*f η-f (2*η)) by ring, abs_sub_comm]
    exact hEmp.trans (mul_le_mul_of_nonneg_left him (by positivity))
  change |e-freeBranchCDF (eigenvalue u) hs (E : ℂ)-d H| ≤ _
  rw [← hAt₀,show e-g 0-d H = (e-d H)-g 0 by ring]
  linarith only [hTri,hEmp',hFG,hF]

/-- Sharp local vertical trace control and an upper-height anchor imply an
absolute comparison of empirical and free counting functions. -/
theorem abs_empiricalSpectralCDF_sub_freeBranchCDF_le {n : ℕ} (hn : 0 < n)
    (u x : UpperEntries n) {s : ℝ} (hs : 0 < s) (E : ℝ) {η H A B C D : ℝ}
    (hη : 0 < η) (hH : 2*η ≤ H) (hB : 0 ≤ B)
    (him : (traceResolvent x E η).im ≤ A)
    (htrace : ∀ t ∈ Icc η H, ‖traceResolvent x E t-freeStieltjes u s E t‖ ≤ B/t)
    (hfree : ∀ t ∈ Ioc 0 (2*η), ‖freeStieltjes u s E t‖ ≤ C)
    (hD : letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      |cauchySpectralCDF (eigenvalue x) E H -
        freeBranchCDF (eigenvalue u) hs ((E : ℂ)+(H : ℂ)*Complex.I)| ≤ D) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    |empiricalSpectralCDF (ascendingGOEEigenvalue x) E -
      freeBranchCDF (eigenvalue u) hs (E : ℂ)| ≤
      4*η*A+D+3*(B/Real.pi)*Real.log (H/η)+4*η*C/Real.pi := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let d := empiricalSpectralCDF (ascendingGOEEigenvalue x) E -
    freeBranchCDF (eigenvalue u) hs (E : ℂ)
  let b := cauchySpectralCDF (eigenvalue x) E H -
    freeBranchCDF (eigenvalue u) hs ((E : ℂ)+(H : ℂ)*Complex.I)
  have h := abs_empiricalSpectralCDF_sub_freeBranchCDF_sub_upperDiff_le
    hn u x hs E hη hH hB him htrace hfree
  change |d-b| ≤ _ at h
  have hBnd : |b| ≤ D := hD
  have hTri := abs_sub_le d b 0
  simp only [sub_zero] at hTri
  change |d| ≤ _
  linarith only [h,hBnd,hTri]

end LevyProbe
