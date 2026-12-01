module

public import Limiting.SectorMap
import Mathlib.Analysis.Complex.Schwarz

/-! Uniqueness of the sector fixed point by the equality case of Schwarz's lemma. -/

@[expose] public section

noncomputable section

open Set
open scoped Real Topology ComplexConjugate

namespace LevyProbe

private def halfPlaneToDisk (a w : ℂ) : ℂ := (w - a) / (w + conj a)

private def diskToHalfPlane (a z : ℂ) : ℂ := (a + z * conj a) / (1 - z)

private theorem cayleyDenominator_ne {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) :
    w + conj a ≠ 0 := by
  intro h
  have hRe := congrArg Complex.re h
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hRe
  linarith

private theorem norm_halfPlaneToDisk_lt_one {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) :
    ‖halfPlaneToDisk a w‖ < 1 := by
  unfold halfPlaneToDisk
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (cayleyDenominator_ne ha hw))]
  have hdiff :
      ‖w + conj a‖ ^ 2 - ‖w - a‖ ^ 2 = 4 * w.re * a.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  have hpos : 0 < 4 * w.re * a.re := by positivity
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private theorem diskDenominator_ne {z : ℂ} (hz : ‖z‖ < 1) : (1 : ℂ) - z ≠ 0 := by
  intro h
  have hz' := (sub_eq_zero.mp h).symm
  simp [hz'] at hz

private theorem re_diskToHalfPlane_pos {a z : ℂ} (ha : 0 < a.re) (hz : ‖z‖ < 1) :
    0 < (diskToHalfPlane a z).re := by
  unfold diskToHalfPlane
  rw [Complex.div_re]
  have habove :
      (a + z * conj a).re * ((1 : ℂ) - z).re +
      (a + z * conj a).im * ((1 : ℂ) - z).im = a.re * (1 - Complex.normSq z) := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.conj_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.conj_im, Complex.one_re,
      Complex.one_im, Complex.normSq_apply]
    ring
  have hSq : Complex.normSq z < 1 := by
    rw [← Complex.sq_norm, ← one_pow 2]
    exact (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr hz
  rw [← add_div, habove]
  exact div_pos (mul_pos ha (sub_pos.mpr hSq))
    (Complex.normSq_pos.mpr (diskDenominator_ne hz))

private theorem diskToHalfPlane_halfPlaneToDisk {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) :
    diskToHalfPlane a (halfPlaneToDisk a w) = w := by
  have hden := cayleyDenominator_ne ha hw
  have hden' := diskDenominator_ne (norm_halfPlaneToDisk_lt_one ha hw)
  unfold halfPlaneToDisk at hden'
  unfold diskToHalfPlane halfPlaneToDisk
  have hsum : a + conj a ≠ 0 := cayleyDenominator_ne ha ha
  field_simp [hden, hden', hsum]
  ring_nf
  field_simp [hsum]

private theorem differentiableAt_halfPlaneToDisk {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) :
    DifferentiableAt ℂ (halfPlaneToDisk a) w :=
  (differentiableAt_id.sub_const a).div (differentiableAt_id.add_const (conj a))
    (cayleyDenominator_ne ha hw)

private theorem differentiableAt_diskToHalfPlane {a z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (diskToHalfPlane a) z := by
  unfold diskToHalfPlane
  refine DifferentiableAt.div ?_ ?_ (diskDenominator_ne hz) <;> fun_prop

private theorem eqOn_id_of_two_disk_fixed_points {f : ℂ → ℂ} {x : ℂ}
    (hDiff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hMap : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1)) (h0 : f 0 = 0)
    (hx : x ∈ Metric.ball (0 : ℂ) 1) (hx₀ : x ≠ 0) (hfx : f x = x) :
    EqOn f id (Metric.ball 0 1) := by
  have hMap' : MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) 1) := by
    rw [h0]
    exact fun y hy => Metric.ball_subset_closedBall (hMap hy)
  have hs : dslope f 0 x = 1 := by
    rw [dslope_of_ne _ hx₀, slope_def_module, h0, hfx]
    simp [smul_eq_mul, hx₀]
  have hEq := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hDiff hMap' hx
    (show ‖dslope f 0 x‖ = (1 : ℝ) / 1 by simp [hs])
  intro y hy
  simpa [h0, hs, smul_eq_mul] using hEq hy

private theorem eqOn_id_of_disk_deriv_eq_one {f : ℂ → ℂ}
    (hDiff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hMap : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1)) (h0 : f 0 = 0)
    (hDeriv : deriv f 0 = 1) : EqOn f id (Metric.ball 0 1) := by
  have hMap' : MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) 1) := by
    rw [h0]
    exact fun y hy => Metric.ball_subset_closedBall (hMap hy)
  have hEq := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hDiff hMap'
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
    (show ‖dslope f 0 0‖ = (1 : ℝ) / 1 by simp [hDeriv])
  intro y hy
  simpa [h0, hDeriv, smul_eq_mul] using hEq hy

private theorem sector_fixedPoint_rigidity {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {F : ℂ → ℂ} (hMapF : MapsTo F {w | sectorInterior p w} {w | sectorInterior p w})
    (hDiffF : ∀ w, sectorInterior p w → DifferentiableAt ℂ F w)
    {w₀ : ℂ} (hInt₀ : sectorInterior p w₀) (hfix₀ : F w₀ = w₀)
    (hRigidity : (∃ w, sectorInterior p w ∧ F w = w ∧ w ≠ w₀) ∨ deriv F w₀ = 1) :
    EqOn F id {w | sectorInterior p w} := by
  let a := w₀ ^ ((p⁻¹ : ℝ) : ℂ)
  have ha : 0 < a.re := re_cpow_inv_pos hp hInt₀
  let C (w : ℂ) := halfPlaneToDisk a (w ^ ((p⁻¹ : ℝ) : ℂ))
  let M (x : ℂ) := (diskToHalfPlane a x) ^ (p : ℂ)
  let f (x : ℂ) := C (F (M x))
  have hC (w : ℂ) (hw : sectorInterior p w) : C w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_halfPlaneToDisk_lt_one ha (re_cpow_inv_pos hp hw)
  have hMC (w : ℂ) (hw : sectorInterior p w) : M (C w) = w := by
    change diskToHalfPlane a (halfPlaneToDisk a (w ^ ((p⁻¹ : ℝ) : ℂ))) ^ (p : ℂ) = w
    rw [diskToHalfPlane_halfPlaneToDisk ha (re_cpow_inv_pos hp hw)]
    exact cpow_inv_cpow_eq hp hp₁.le (sectorInterior_sector hp.le hp₁.le hw)
  have hM (x : ℂ) (hx : x ∈ Metric.ball (0 : ℂ) 1) : sectorInterior p (M x) := by
    have hn : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    exact sectorInterior_cpow_pos hp hp₁ (re_diskToHalfPlane_pos ha hn)
  have hMap : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun x hx => hC _ (hMapF (hM x hx))
  have hDiffM (x : ℂ) (hx : x ∈ Metric.ball 0 1) : DifferentiableAt ℂ M x := by
    have hn : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hslitM : diskToHalfPlane a x ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (.inl (re_diskToHalfPlane_pos ha hn))
    exact (differentiableAt_diskToHalfPlane hn).cpow (differentiableAt_const _) hslitM
  have hDiffC (w : ℂ) (hw : sectorInterior p w) : DifferentiableAt ℂ C w := by
    have hslitC : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl hw.1)
    have hdPow : DifferentiableAt ℂ (fun v : ℂ => v ^ ((p⁻¹ : ℝ) : ℂ)) w :=
      differentiableAt_id.cpow (differentiableAt_const _) hslitC
    exact (differentiableAt_halfPlaneToDisk ha (re_cpow_inv_pos hp hw)).comp w hdPow
  have hDiff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    intro x hx
    exact ((hDiffC _ (hMapF (hM x hx))).comp x
      ((hDiffF _ (hM x hx)).comp x (hDiffM _ hx))).differentiableWithinAt
  have hC₀ : C w₀ = 0 := by
    change halfPlaneToDisk a a = 0
    simp [halfPlaneToDisk]
  have hM₀ : M 0 = w₀ := by rw [← hC₀, hMC _ hInt₀]
  have hf₀ : f 0 = 0 := by
    change C (F (M 0)) = 0
    rw [hM₀, hfix₀, hC₀]
  have hId : EqOn f id (Metric.ball 0 1) := by
    rcases hRigidity with ⟨w₁, hInt₁, hfix₁, hne⟩ | hDeriv
    · have hC₁ : C w₁ ≠ 0 := by
        intro h
        exact hne ((hMC _ hInt₁).symm.trans ((congrArg M h).trans hM₀))
      have hf₁ : f (C w₁) = C w₁ := by
        change C (F (M (C w₁))) = C w₁
        rw [hMC _ hInt₁, hfix₁]
      exact eqOn_id_of_two_disk_fixed_points hDiff hMap hf₀ (hC _ hInt₁) hC₁ hf₁
    · apply eqOn_id_of_disk_deriv_eq_one hDiff hMap hf₀
      have hDC := (hDiffC _ hInt₀).hasDerivAt
      have hDM := (hDiffM 0 (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))).hasDerivAt
      have hDF := (hDiffF _ hInt₀).hasDerivAt
      have hDM' : HasDerivAt M (deriv M 0) (C w₀) := by rwa [hC₀]
      have hComp := hDM'.comp w₀ hDC
      have hEq : id =ᶠ[𝓝 w₀] M ∘ C := by
        filter_upwards [(isOpen_sectorInterior hp hp₁).mem_nhds hInt₀] with w hw
        exact (hMC _ hw).symm
      have hMul : deriv M 0 * deriv C w₀ = 1 :=
        (hComp.congr_of_eventuallyEq hEq).unique (hasDerivAt_id w₀)
      have hDF' : HasDerivAt F 1 (M 0) := by rwa [hM₀, ← hDeriv]
      have hDC' : HasDerivAt C (deriv C w₀) (F (M 0)) := by rwa [hM₀, hfix₀]
      have hD := hDC'.comp 0 (hDF'.comp 0 hDM)
      have hD' : HasDerivAt f 1 0 := by
        change HasDerivAt (C ∘ F ∘ M) 1 0
        simpa [one_mul, mul_comm (deriv C w₀), hMul] using hD
      exact hD'.deriv
  intro w hw
  have h : C (F (M (C w))) = C w := hId (hC _ hw)
  rw [hMC _ hw] at h
  have h' := congrArg M h
  rwa [hMC _ (hMapF hw), hMC _ hw] at h'

/-- Schwarz's lemma gives uniqueness of an interior fixed point of a holomorphic sector
self-map as soon as the map differs from the identity at some interior point. -/
theorem sectorInterior_fixedPoint_unique {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {F : ℂ → ℂ} (hMapF : MapsTo F {w | sectorInterior p w} {w | sectorInterior p w})
    (hDiffF : ∀ w, sectorInterior p w → DifferentiableAt ℂ F w)
    (hNotId : ∃ w, sectorInterior p w ∧ F w ≠ w)
    {w₀ w₁ : ℂ} (hInt₀ : sectorInterior p w₀) (hInt₁ : sectorInterior p w₁)
    (hfix₀ : F w₀ = w₀) (hfix₁ : F w₁ = w₁) : w₀ = w₁ := by
  by_contra hne
  obtain ⟨w, hw, hn⟩ := hNotId
  exact hn (sector_fixedPoint_rigidity hp hp₁ hMapF hDiffF hInt₀ hfix₀
    (.inl ⟨w₁, hInt₁, hfix₁, fun h => hne h.symm⟩) hw)

/-- At an interior fixed point of a nonidentity holomorphic sector self-map, the derivative
cannot equal one. -/
theorem sectorInterior_fixedPoint_deriv_ne_one {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {F : ℂ → ℂ} (hMapF : MapsTo F {w | sectorInterior p w} {w | sectorInterior p w})
    (hDiffF : ∀ w, sectorInterior p w → DifferentiableAt ℂ F w)
    (hNotId : ∃ w, sectorInterior p w ∧ F w ≠ w)
    {w₀ : ℂ} (hInt₀ : sectorInterior p w₀) (hfix₀ : F w₀ = w₀) : deriv F w₀ ≠ 1 := by
  intro hDeriv
  obtain ⟨w, hw, hn⟩ := hNotId
  exact hn (sector_fixedPoint_rigidity hp hp₁ hMapF hDiffF hInt₀ hfix₀ (.inr hDeriv) hw)

/-- `psi`: a second sector fixed point would force the conjugate disk map to be the identity,
contradicting the uniform upper-half-plane radius bound. -/
theorem phi_sector_fixedPoint_unique {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z w₀ w₁ : ℂ} (hz : 0 < z.im) (hw₀ : sector (α / 2) w₀) (hw₁ : sector (α / 2) w₁)
    (hfix₀ : phi α z w₀ = w₀) (hfix₁ : phi α z w₁ = w₁) : w₀ = w₁ := by
  let p := α / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  have hInt₀ : sectorInterior p w₀ := hfix₀ ▸ sectorInterior_phi hα hα₂ hz hw₀
  have hInt₁ : sectorInterior p w₁ := hfix₁ ▸ sectorInterior_phi hα hα₂ hz hw₁
  refine sectorInterior_fixedPoint_unique hp hp₁
    (fun _ hw => sectorInterior_phi hα hα₂ hz (sectorInterior_sector hp.le hp₁.le hw))
    (fun _ hw => differentiableAt_phi hα hα₂ hz hw.1) ?_ hInt₀ hInt₁ hfix₀ hfix₁
  let R := z.im ^ (-p)
  have hR : 0 ≤ R := Real.rpow_nonneg hz.le _
  have hRpos : 0 < R + 1 := by linarith
  let W : ℂ := ((R + 1 : ℝ) : ℂ)
  have hIntW : sectorInterior p W := by
    refine ⟨hRpos, ?_⟩
    change |(((R + 1 : ℝ) : ℂ)).arg| < Real.pi * p / 2
    rw [Complex.arg_ofReal_of_nonneg hRpos.le, abs_zero]
    positivity
  refine ⟨W, hIntW, ?_⟩
  intro hfixW
  have hRBound : ‖phi α z W‖ ≤ R :=
    norm_phi_le hα hα₂ hz hIntW.1.le
  rw [hfixW] at hRBound
  change ‖((R + 1 : ℝ) : ℂ)‖ ≤ R at hRBound
  rw [Complex.norm_of_nonneg hRpos.le] at hRBound
  linarith

/-- `psi`: existence and uniqueness in the manuscript's closed sector. -/
theorem existsUnique_phi_sector_fixedPoint {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z : ℂ} (hz : 0 < z.im) :
    ∃! w, sector (α / 2) w ∧ phi α z w = w := by
  obtain ⟨w, hw, hfix⟩ := exists_phi_sector_fixedPoint hα hα₂ hz
  refine ⟨w, ⟨hw, hfix⟩, ?_⟩
  intro u hu
  exact phi_sector_fixedPoint_unique hα hα₂ hz hu.1 hw hu.2 hfix

/-- `psi`: the definition in Challenge selects the physical fixed point on its domain. -/
theorem fixedPoint_spec {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z : ℂ} (hz : 0 < z.im) :
    sector (α / 2) (fixedPoint α z) ∧ phi α z (fixedPoint α z) = fixedPoint α z := by
  have h := existsUnique_phi_sector_fixedPoint hα hα₂ hz
  unfold fixedPoint
  rw [dite_eq_left h]
  exact Classical.choose_spec h.exists

/-- `stieltjespsi`: the physical Stieltjes transform has positive imaginary part. -/
theorem im_stieltjes_pos {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) {z : ℂ} (hz : 0 < z.im) :
    0 < (stieltjes α z).im := by
  rw [stieltjes, Complex.I_mul_im]
  exact re_psi_pos hα hα₂ hz (fixedPoint_spec hα hα₂ hz).1

end LevyProbe
