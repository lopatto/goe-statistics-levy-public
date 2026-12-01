module

public import Limiting.FixedPoint
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-! Boundary values at small energies, starting from the simple positive fixed point at zero. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Real Topology

namespace LevyProbe

private def zeroCoefficient (p : ℝ) : ℝ :=
  (p * Real.Gamma p * Real.Gamma (1 - p))⁻¹

private theorem zeroCoefficient_pos {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    0 < zeroCoefficient p :=
  inv_pos.mpr (mul_pos (mul_pos hp (Real.Gamma_pos_of_pos hp))
    (Real.Gamma_pos_of_pos (by linarith)))

/-- The positive fixed point of the scalar map with zero spectral parameter. -/
private def zeroSeed (p : ℝ) : ℝ := Real.sqrt (zeroCoefficient p)

private theorem zeroSeed_pos {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    0 < zeroSeed p :=
  Real.sqrt_pos_of_pos (zeroCoefficient_pos hp hp₁)

private theorem zeroSeed_sq {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    zeroSeed p ^ 2 = zeroCoefficient p :=
  Real.sq_sqrt (zeroCoefficient_pos hp hp₁).le

private theorem phi_zero_eq {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) {w : ℂ}
    (hw : 0 < w.re) : phi α 0 w = (zeroCoefficient (α / 2) : ℂ) / w := by
  let p := α / 2
  let c := Real.Gamma (1 - p)
  let b := (c : ℂ) * w
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  have hb : 0 < b.re := by
    change 0 < ((c : ℂ) * w).re
    rw [Complex.re_ofReal_mul]
    exact mul_pos hc hw
  have hGamma : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have hsub : (p : ℂ) * laplaceMoment p (p - 1) 0 w =
      ∫ u in Ioi (0 : ℝ), Complex.exp (-(b * (u : ℂ))) := by
    rw [laplaceMoment, ← integral_const_mul,
      ← integral_comp_rpow_Ioi_of_pos (g := fun u => Complex.exp (-(b * (u : ℂ)))) hp]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [laplaceIntegrand, mul_zero, Complex.exp_zero, one_mul, Complex.real_smul,
      Complex.ofReal_mul, mul_assoc]
    congr 2
    apply congrArg Complex.exp
    change -((c : ℂ) * ((t ^ p : ℝ) : ℂ)) * w = -((c : ℂ) * w * ((t ^ p : ℝ) : ℂ))
    ring
  rw [show (∫ u in Ioi (0 : ℝ), Complex.exp (-(b * (u : ℂ)))) = b⁻¹ by
    simpa [neg_mul, one_div] using integral_exp_mul_complex_Ioi
      (a := -b) (by simpa using hb) 0] at hsub
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hMoment : laplaceMoment p (p - 1) 0 w = b⁻¹ / (p : ℂ) :=
    (eq_div_iff hpC).mpr (by simpa only [mul_comm] using hsub)
  rw [phi_eq_laplaceMoment]
  change laplaceMoment p (p - 1) 0 w / (Real.Gamma p : ℂ) =
    (zeroCoefficient p : ℂ) / w
  rw [hMoment, zeroCoefficient]
  push_cast
  dsimp [b, c] at *
  ring

private theorem phi_zero_seed {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) :
    phi α 0 (zeroSeed (α / 2) : ℂ) = (zeroSeed (α / 2) : ℂ) := by
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  have hy : 0 < zeroSeed (α / 2) := zeroSeed_pos hp hp₁
  rw [phi_zero_eq hα hα₂ (by simpa using hy), ← zeroSeed_sq hp hp₁, Complex.ofReal_pow]
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr hy.ne')).mpr (by ring)

private theorem hasDerivAt_phi_zero_seed {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) :
    HasDerivAt (phi α 0) (-1) (zeroSeed (α / 2) : ℂ) := by
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  let w₀ : ℂ := (zeroSeed (α / 2) : ℝ)
  have hw : 0 < w₀.re := zeroSeed_pos hp hp₁
  have hwne : w₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (zeroSeed_pos hp hp₁).ne'
  have hd := (hasDerivAt_const w₀ (zeroCoefficient (α / 2) : ℂ)).div (hasDerivAt_id w₀) hwne
  have heq : (fun w : ℂ => (zeroCoefficient (α / 2) : ℂ) / w) =ᶠ[𝓝 w₀] phi α 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with w h
    exact (phi_zero_eq hα hα₂ h).symm
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  change (0 * w₀ - (zeroCoefficient (α / 2) : ℂ) * 1) / w₀ ^ 2 = -(1 : ℂ)
  have hwSq : w₀ ^ 2 = (zeroCoefficient (α / 2) : ℂ) := by
    rw [← Complex.ofReal_pow, zeroSeed_sq hp hp₁]
  rw [zero_mul, mul_one, zero_sub, ← hwSq, neg_div, div_self (pow_ne_zero _ hwne)]

private theorem re_psi_zero_seed_pos {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) :
    0 < (psi α 0 (zeroSeed (α / 2) : ℂ)).re := by
  let p := α / 2
  let c := Real.Gamma (1 - p)
  let y := zeroSeed p
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  have hcy : 0 < c * y :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith)) (zeroSeed_pos hp hp₁)
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(c * y) * t ^ p)) (Ioi (0 : ℝ)) := by
    simpa [Real.rpow_zero] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) hp hcy
  have hform (t : ℝ) : laplaceIntegrand p 0 (y : ℂ) t =
      (Real.exp (-(c * y) * t ^ p) : ℂ) := by
    unfold laplaceIntegrand
    simp only [mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_exp]
    apply congrArg Complex.exp
    change -(c * t ^ p : ℝ) * (y : ℂ) = ((-(c * y) * t ^ p : ℝ) : ℂ)
    push_cast
    ring
  unfold psi
  change 0 < (∫ t in Ioi (0 : ℝ), laplaceIntegrand p 0 (y : ℂ) t).re
  simp_rw [hform]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hint).mpr
  have hsupport : Function.support (fun t : ℝ => Real.exp (-(c * y) * t ^ p)) = univ := by
    ext t
    simp [ne_of_gt (Real.exp_pos _)]
  rw [hsupport, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  simp

private def averagedPhi (α : ℝ) (z w : ℂ) : ℂ := (w + phi α z w) / 2

private def averagedPhiDeriv (α : ℝ) (z w : ℂ) : ℂ :=
  (1 - (Real.Gamma (1 - α / 2) : ℂ) *
    laplaceMoment (α / 2) (α / 2 - 1 + α / 2) z w / (Real.Gamma (α / 2) : ℂ)) / 2

private theorem hasDerivAt_averagedPhi {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 < w.re) :
    HasDerivAt (averagedPhi α z) (averagedPhiDeriv α z w) w := by
  change HasDerivAt (fun v => (v + phi α z v) / 2) _ w
  simpa only [averagedPhiDeriv, Pi.add_apply, id_eq, neg_mul, neg_div, sub_eq_add_neg] using
    ((hasDerivAt_id w).add (hasDerivAt_phi_of_nonneg hα hα₂ hz hw)).div_const (2 : ℂ)

private theorem continuousOn_averagedPhi {α b : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hb : 0 < b) :
    ContinuousOn (fun v : ℂ × ℂ => averagedPhi α v.1 v.2) {v | 0 ≤ v.1.im ∧ b ≤ v.2.re} := by
  unfold averagedPhi
  simp only [phi_eq_laplaceMoment]
  refine (continuous_snd.continuousOn.add (ContinuousOn.div_const ?_ _)).div_const _
  exact continuousOn_laplaceMoment (by linarith) (by linarith) (by linarith)
    le_rfl hb.le (.inr hb)

private theorem continuousOn_averagedPhiDeriv {α b : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    (hb : 0 < b) :
    ContinuousOn (fun v : ℂ × ℂ => averagedPhiDeriv α v.1 v.2)
      {v | 0 ≤ v.1.im ∧ b ≤ v.2.re} := by
  unfold averagedPhiDeriv
  refine (continuousOn_const.sub ((continuousOn_const.mul ?_).div_const _)).div_const _
  exact continuousOn_laplaceMoment (by linarith) (by linarith) (by linarith)
    le_rfl hb.le (.inr hb)

private def spectralDisk (R : ℝ) : Set ℂ :=
  Metric.closedBall 0 R ∩ {z | 0 ≤ z.im}

private theorem local_contraction_bounds {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) :
    ∃ R > 0, ∃ r > 0, let w₀ : ℂ := (zeroSeed (α / 2) : ℝ)
      Metric.closedBall w₀ r ⊆ {w | sectorInterior (α / 2) w ∧ w₀.re / 2 ≤ w.re} ∧
      ∀ z ∈ spectralDisk R,
        MapsTo (averagedPhi α z) (Metric.closedBall w₀ r) (Metric.closedBall w₀ r) ∧
        LipschitzOnWith (1 / 2 : ℝ≥0) (averagedPhi α z) (Metric.closedBall w₀ r) := by
  let p := α / 2
  let w₀ : ℂ := (zeroSeed p : ℝ)
  let b := w₀.re / 2
  let S : Set (ℂ × ℂ) := {v | 0 ≤ v.1.im ∧ b ≤ v.2.re}
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  have hw₀ : 0 < w₀.re := zeroSeed_pos hp hp₁
  have hb : 0 < b := half_pos hw₀
  have hSb : ((0 : ℂ), w₀) ∈ S := ⟨by simp, by dsimp [b]; linarith⟩
  have hwSector : sectorInterior p w₀ := by
    refine ⟨hw₀, ?_⟩
    change |((zeroSeed p : ℝ) : ℂ).arg| < _
    rw [Complex.arg_ofReal_of_nonneg (zeroSeed_pos hp hp₁).le, abs_zero]
    positivity
  have hOpen : IsOpen ({w | sectorInterior p w ∧ b < w.re} : Set ℂ) :=
    (isOpen_sectorInterior hp hp₁).inter (isOpen_lt continuous_const Complex.continuous_re)
  obtain ⟨r₀, hr₀, hr₀sub⟩ := Metric.mem_nhds_iff.mp
    (hOpen.mem_nhds (show sectorInterior p w₀ ∧ b < w₀.re from ⟨hwSector, by dsimp [b]; linarith⟩))
  have hDerivZero : averagedPhiDeriv α 0 w₀ = 0 := by
    have hd := (hasDerivAt_id w₀).add (hasDerivAt_phi_zero_seed hα hα₂)
    have hd' : HasDerivAt (averagedPhi α 0) 0 w₀ := by
      change HasDerivAt (fun v => (v + phi α 0 v) / 2) 0 w₀
      simpa only [Pi.add_apply, id_eq, add_neg_cancel, zero_div] using
        hd.div_const (2 : ℂ)
    exact (hasDerivAt_averagedPhi hα hα₂ (z := 0) (by simp) hw₀).unique hd'
  have hContD := continuousOn_averagedPhiDeriv hα hα₂ hb
  obtain ⟨δ, hδ, hD⟩ := (Metric.continuousWithinAt_iff.mp (hContD _ hSb)) (1 / 2) (by norm_num)
  let r := min r₀ δ / 2
  have hr : 0 < r := half_pos (lt_min hr₀ hδ)
  have hrr₀ : r < r₀ := by dsimp [r]; linarith [min_le_left r₀ δ]
  have hrδ : r < δ := by dsimp [r]; linarith [min_le_right r₀ δ]
  have hB : Metric.closedBall w₀ r ⊆ {w | sectorInterior p w ∧ b ≤ w.re} := by
    intro w hw
    have h := hr₀sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt hrr₀))
    exact ⟨h.1, h.2.le⟩
  have hCenter : averagedPhi α 0 w₀ = w₀ := by
    have h := phi_zero_seed hα hα₂
    change phi α 0 w₀ = w₀ at h
    rw [averagedPhi, h]
    ring
  have hContAtCenter : ContinuousOn (fun z => averagedPhi α z w₀) {z : ℂ | 0 ≤ z.im} :=
    (continuousOn_averagedPhi hα hα₂ hb).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun z hz => ⟨hz, hSb.2⟩)
  obtain ⟨ε, hε, hεCenter⟩ :=
    (Metric.continuousWithinAt_iff.mp (hContAtCenter 0 (by simp))) (r / 2) (half_pos hr)
  let R := min ε δ / 2
  have hR : 0 < R := half_pos (lt_min hε hδ)
  have hRδ : R < δ := by dsimp [R]; linarith [min_le_right ε δ]
  have hRε : R < ε := by dsimp [R]; linarith [min_le_left ε δ]
  refine ⟨R, hR, r, hr, hB, ?_⟩
  intro z hz
  have hdom (w : ℂ) (hw : w ∈ Metric.closedBall w₀ r) : (z, w) ∈ S := ⟨hz.2, (hB hw).2⟩
  have hDle (w : ℂ) (hw : w ∈ Metric.closedBall w₀ r) :
      ‖averagedPhiDeriv α z w‖₊ ≤ (1 / 2 : ℝ≥0) := by
    have hdist : dist (z, w) (0, w₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_closedBall.mp hz.1).trans_lt hRδ,
        (Metric.mem_closedBall.mp hw).trans_lt hrδ⟩
    have h := hD (hdom w hw) hdist
    rw [hDerivZero, dist_zero_right] at h
    exact_mod_cast h.le
  have hLip := (convex_closedBall w₀ r).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun w hw => (hasDerivAt_averagedPhi hα hα₂ hz.2 (hB hw).1.1).hasDerivWithinAt) hDle
  refine ⟨?_, hLip⟩
  intro w hw
  have hcenterChange : dist (averagedPhi α z w₀) w₀ < r / 2 := by
    have h := hεCenter hz.2 ((Metric.mem_closedBall.mp hz.1).trans_lt hRε)
    rwa [hCenter] at h
  have hcB : w₀ ∈ Metric.closedBall w₀ r := Metric.mem_closedBall_self hr.le
  have hstep := hLip.dist_le_mul w hw w₀ hcB
  have hdist := dist_triangle (averagedPhi α z w) (averagedPhi α z w₀) w₀
  have hw' := Metric.mem_closedBall.mp hw
  change (dist (averagedPhi α z w) (averagedPhi α z w₀)) ≤ (1 / 2 : ℝ) * dist w w₀ at hstep
  exact Metric.mem_closedBall.mpr (by linarith)

/-- A continuous branch through the positive zero-energy solution, identified with
`fixedPoint` wherever the spectral height is positive. -/
private theorem continuous_local_branch {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) :
    ∃ R > 0, ∃ w : ℂ → ℂ,
      w 0 = (zeroSeed (α / 2) : ℂ) ∧ ContinuousOn w (spectralDisk R) ∧
      (∀ z ∈ spectralDisk R, (zeroSeed (α / 2)) / 2 ≤ (w z).re) ∧
      ∀ z ∈ spectralDisk R, 0 < z.im → w z = fixedPoint α z := by
  classical
  obtain ⟨R, hR, r, hr, hB, hF⟩ := local_contraction_bounds hα hα₂
  let w₀ : ℂ := (zeroSeed (α / 2) : ℝ)
  let B := Metric.closedBall w₀ r
  let S := spectralDisk R
  have hseed : w₀ ∈ B := Metric.mem_closedBall_self hr.le
  have h0 : (0 : ℂ) ∈ S := ⟨Metric.mem_closedBall_self hR.le, by simp⟩
  have hExist (z : ℂ) (hz : z ∈ S) :
      ∃ w, w ∈ B ∧ averagedPhi α z w = w := by
    obtain ⟨hMaps, hLip⟩ := hF z hz
    have hContr : ContractingWith (1 / 2 : ℝ≥0) (hMaps.restrict (averagedPhi α z) B B) := by
      refine ⟨by norm_num, ?_⟩
      rw [lipschitzWith_iff_dist_le_mul]
      intro u v
      exact hLip.dist_le_mul u u.2 v v.2
    obtain ⟨w, hw, hfix, _, _⟩ := hContr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
      hMaps hseed (edist_ne_top w₀ (averagedPhi α z w₀))
    exact ⟨w, hw, hfix⟩
  let w (z : ℂ) : ℂ := if hz : z ∈ S then Classical.choose (hExist z hz) else w₀
  have hw (z : ℂ) (hz : z ∈ S) : w z ∈ B ∧ averagedPhi α z (w z) = w z := by
    dsimp only [w]
    rw [dite_eq_left hz]
    exact Classical.choose_spec (hExist z hz)
  have h0fixed : averagedPhi α 0 w₀ = w₀ := by
    unfold averagedPhi
    change (w₀ + phi α 0 w₀) / 2 = w₀
    have h : phi α 0 w₀ = w₀ := phi_zero_seed hα hα₂
    rw [h]
    ring
  have hw0 : w 0 = w₀ := by
    have h := (hF 0 h0).2.dist_le_mul (w 0) (hw 0 h0).1 w₀ hseed
    rw [(hw 0 h0).2, h0fixed] at h
    change dist (w 0) w₀ ≤ (1 / 2 : ℝ) * dist (w 0) w₀ at h
    exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
  have hRe : ∀ z ∈ S, w₀.re / 2 ≤ (w z).re := fun z hz => (hB (hw z hz).1).2
  refine ⟨R, hR, w, hw0, ?_, hRe, ?_⟩
  · rw [Metric.continuousOn_iff]
    intro z₀ hz₀ ε hε
    have hb : 0 < w₀.re / 2 := half_pos (zeroSeed_pos (by linarith) (by linarith))
    have hCont : ContinuousOn (fun z => averagedPhi α z (w z₀)) S :=
      (continuousOn_averagedPhi hα hα₂ hb).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun z hz => ⟨hz.2, hRe z₀ hz₀⟩)
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousOn_iff.mp hCont z₀ hz₀ (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun z hz hzδ => ?_⟩
    have hLip := (hF z hz).2.dist_le_mul (w z) (hw z hz).1 (w z₀) (hw z₀ hz₀).1
    have htri := dist_triangle (averagedPhi α z (w z)) (averagedPhi α z (w z₀))
      (averagedPhi α z₀ (w z₀))
    change dist (averagedPhi α z (w z)) (averagedPhi α z (w z₀)) ≤
      (1 / 2 : ℝ) * dist (w z) (w z₀) at hLip
    rw [(hw z hz).2] at hLip
    rw [(hw z hz).2, (hw z₀ hz₀).2] at htri
    have hChange := hc z hz hzδ
    rw [(hw z₀ hz₀).2] at hChange
    linarith
  · intro z hz hzi
    have hwp := (hB (hw z hz).1).1
    have hφ : phi α z (w z) = w z := by
      have h := (hw z hz).2
      unfold averagedPhi at h
      linear_combination 2 * h
    exact phi_sector_fixedPoint_unique hα hα₂ hzi
      (sectorInterior_sector (by linarith) (by linarith) hwp)
      (fixedPoint_spec hα hα₂ hzi).1 hφ (fixedPoint_spec hα hα₂ hzi).2

theorem density_eq_of_upper_limit {α E r : ℝ}
    (h : Tendsto (fun z : ℂ => (stieltjes α z).im / Real.pi)
      (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 r)) : density α E = r := by
  classical
  let z (η : ℝ) := (E : ℂ) + Complex.I * (η : ℂ)
  have hzcont : Continuous z := continuous_const.add
    (continuous_const.mul Complex.continuous_ofReal)
  have hz0 : z 0 = (E : ℂ) := by simp [z]
  have ht : Tendsto z (𝓝[Ioi (0 : ℝ)] 0) (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · rw [← hz0]
      exact (hzcont.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      simpa [z, Complex.I_mul_im] using hη
  have hv : Tendsto (fun η : ℝ => (stieltjes α (z η)).im / Real.pi)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 r) := h.comp ht
  have hExists : ∃ r' : ℝ, Tendsto (fun η : ℝ => (stieltjes α (z η)).im / Real.pi)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 r') := ⟨r, hv⟩
  unfold density
  change (if h : ∃ r' : ℝ, Tendsto (fun η : ℝ => (stieltjes α (z η)).im / Real.pi)
    (𝓝[Ioi (0 : ℝ)] 0) (𝓝 r') then Classical.choose h else 0) = r
  rw [dite_eq_left hExists]
  exact tendsto_nhds_unique (Classical.choose_spec hExists) hv

/-- `stieltjespsi`: at every exponent in `(0, 2)` the physical boundary density is
strictly positive and continuous from above throughout a closed interval about zero. -/
theorem positive_boundary_near_zero {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) :
    ∃ c > 0, ∀ E ∈ Icc (-c) c, 0 < density α E ∧
      Tendsto (fun z : ℂ => (stieltjes α z).im / Real.pi)
        (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (density α E)) := by
  obtain ⟨R, hR, w, hw0, hwCont, hwRe, hwFix⟩ := continuous_local_branch hα hα₂
  let f (z : ℂ) := (psi α z (w z)).re / Real.pi
  let b := zeroSeed (α / 2) / 2
  have hb : 0 < b := half_pos (zeroSeed_pos (by linarith) (by linarith))
  have hFCont : ContinuousOn f (spectralDisk R) := by
    unfold f
    simp only [psi_eq_laplaceMoment]
    refine (Complex.continuous_re.comp_continuousOn ?_).div_const _
    exact (continuousOn_laplaceMoment (p := α / 2) (r := 0) (a := 0) (b := b)
      (by linarith) (by linarith) (by norm_num) le_rfl hb.le (.inr hb)).comp
      (continuousOn_id.prodMk hwCont) (fun z hz => ⟨hz.2, hwRe z hz⟩)
  have hf0 : 0 < f 0 := by
    unfold f
    rw [hw0]
    exact div_pos (re_psi_zero_seed_pos hα hα₂) Real.pi_pos
  have h0 : (0 : ℂ) ∈ spectralDisk R := ⟨Metric.mem_closedBall_self hR.le, by simp⟩
  obtain ⟨ε, hε, hPositive⟩ := Metric.continuousOn_iff.mp hFCont 0 h0 (f 0) hf0
  let c := min R ε / 2
  have hc : 0 < c := half_pos (lt_min hR hε)
  have hcR : c < R := by dsimp [c]; linarith [min_le_left R ε]
  have hcε : c < ε := by dsimp [c]; linarith [min_le_right R ε]
  refine ⟨c, hc, ?_⟩
  intro E hE
  have hdist : dist (E : ℂ) 0 ≤ c := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hE
  have hES : (E : ℂ) ∈ spectralDisk R :=
    ⟨Metric.mem_closedBall.mpr (hdist.trans hcR.le), by simp⟩
  have hPos : 0 < f (E : ℂ) := by
    have h := hPositive (E : ℂ) hES (hdist.trans_lt hcε)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  have hSpectral : spectralDisk R ∈ 𝓝[{z : ℂ | 0 < z.im}] (E : ℂ) := by
    have hBall : Metric.ball (0 : ℂ) R ∈ 𝓝 (E : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (hdist.trans_lt hcR))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hBall, self_mem_nhdsWithin]
      with z hzb hzi
    exact ⟨Metric.ball_subset_closedBall hzb, le_of_lt hzi⟩
  have hLimit : Tendsto (fun z : ℂ => (stieltjes α z).im / Real.pi)
      (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (f (E : ℂ))) := by
    refine ((hFCont (E : ℂ) hES).mono_left (nhdsWithin_le_of_mem hSpectral)).congr' ?_
    filter_upwards [hSpectral, self_mem_nhdsWithin] with z hz hzi
    unfold f
    rw [hwFix z hz hzi, stieltjes, Complex.I_mul_im]
  have hd := density_eq_of_upper_limit hLimit
  rw [hd]
  exact ⟨hPos, hLimit⟩

end LevyProbe
