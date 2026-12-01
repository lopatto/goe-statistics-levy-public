module

public import Gaussian.GOEUniformMicroscopicTranslate
public import Gaussian.MicroscopicAffineTestEnvelope
import Gaussian.ShortRangeUniformTime

/-! Fixed-test universality transfers to bounded moving microscopic centers. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace LevyProbe

/-- `universalityperturbation2`: the normalized comparison for fixed smooth
compact tests remains valid when the test has a moving bounded microscopic
translation and a dilation tending to one. -/
theorem tendsto_factorialTest_of_moving_affine_test {k : ℕ} (hk : 0 < k)
    (goeCompact : GOECompactBound) (μ : MatrixLaws) [∀ n, IsProbabilityMeasure (μ n)]
    (E ρ q d : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 1)) {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ᶠ n in atTop, |d n| ≤ M)
    (hNative : ∀ T : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ T → HasCompactSupport T →
      Tendsto (fun n => factorialTest (μ n) (E n) (ρ n) T-
        factorialTest (goe n) 0 (semicircleDensity 0) T) atTop (𝓝 0))
    {F : (Fin k → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    Tendsto (fun n => factorialTest (μ n) (E n) (ρ n)
      (fun v => F (fun i => q n*v i+d n))-factorialTest (goe n) 0 (semicircleDensity 0) F) atTop (𝓝 0) := by
  let U := M+1
  have hU : 0 < U := by dsimp only [U]; linarith only [hM]
  have hMU : M ≤ U := by dsimp only [U]; linarith
  obtain ⟨H,hH,hHc,hH₀,hBump⟩ := exists_microscopicAffineTestEnvelope hF.continuous hFc hU.le
  obtain ⟨C,hC⟩ := goeCompact k hk H hH hHc hH₀
  obtain ⟨BF,hBF⟩ := hFc.exists_bound_of_continuous hF.continuous
  obtain ⟨BH,hBH⟩ := hHc.exists_bound_of_continuous hH.continuous
  let B := max C 0+1
  have hB : 0 < B := by dsimp only [B]; have h := le_max_right C 0; linarith only [h]
  have hEnvelope : ∀ᶠ n in atTop, factorialTest (μ n) (E n) (ρ n) H ≤ B := by
    filter_upwards [Metric.tendsto_nhds.mp (hNative H hH hHc) 1 one_pos,eventually_ge_atTop k]
      with n hn hkn
    have hNativeBound := (le_abs_self _).trans_lt (by simpa only [dist_zero_right,Real.norm_eq_abs] using hn)
    have hGoBound : factorialTest (goe n) 0 (semicircleDensity 0) H ≤ C := by
      simpa only [factorialTest,sub_zero] using hC n hkn
    dsimp only [B]
    linarith only [hNativeBound,hGoBound,le_max_left C 0]
  let G (a : ℝ) (v : Fin k → ℝ) := F (fun i => v i+a)
  have hG (a : ℝ) : ContDiff ℝ ∞ (G a) := by
    change ContDiff ℝ ∞ (F ∘ (fun v : Fin k → ℝ => v+(fun _ => a)))
    exact hF.comp (contDiff_id.add contDiff_const)
  have hGc (a : ℝ) : HasCompactSupport (G a) := hFc.comp_homeomorph (Homeomorph.addRight (fun _ => a))
  have hFix (a : ℝ) : Tendsto (fun n => factorialTest (μ n) (E n) (ρ n) (G a)-
      factorialTest (goe n) 0 (semicircleDensity 0) F) atTop (𝓝 0) := by
    have hTranslate : Tendsto (fun n => factorialTest (goe n) 0 (semicircleDensity 0) (G a)-
        factorialTest (goe n) 0 (semicircleDensity 0) F) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [eventually_norm_goe_factorialTest_translate_sub_lt hk hF.continuous hFc
        (abs_nonneg a) hε] with n hn
      simpa only [dist_zero_right,G] using hn a le_rfl
    have h := (hNative (G a) (hG a) (hGc a)).add hTranslate
    simp only [add_zero] at h
    exact h.congr' (Eventually.of_forall fun _ => by ring)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,hηBump⟩ := hBump (ε/(2*B)) (div_pos hε (by positivity))
  obtain ⟨m,hm⟩ := exists_nat_gt ((2*U)/η)
  have hm' : 0 < (m : ℝ) := (div_pos (by positivity) hη).trans hm
  have hWidth : (U-(-U))/(m : ℝ) < η := by
    apply (div_lt_iff₀ hm').mpr
    linarith only [(div_lt_iff₀ hη).mp hm]
  obtain ⟨grid,_,hGrid,hNear⟩ := exists_shortRange_uniform_time_grid
    (show -U < U by linarith only [hU]) (Nat.cast_pos.mp hm')
  have hFinite : ∀ᶠ n in atTop, ∀ a ∈ grid,
      ‖factorialTest (μ n) (E n) (ρ n) (G a)-factorialTest (goe n) 0 (semicircleDensity 0) F‖ < ε/2 := by
    apply (Filter.eventually_all_finite grid.finite_toSet).mpr
    intro a _
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp (hFix a) (ε/2) (half_pos hε)
  filter_upwards [hEnvelope,hFinite,Metric.tendsto_nhds.mp hq η hη,hd] with n hE hMany hScale hShift
  let T := fun v : Fin k → ℝ => F (fun i => q n*v i+d n)
  have hT : Measurable T := hF.continuous.measurable.comp (Measurable.of_eval fun i => by fun_prop)
  have hShift' : d n ∈ Icc (-U) U := abs_le.mp (hShift.trans hMU)
  obtain ⟨a,ha,hda⟩ := hNear (d n) hShift'
  have ha' : |a| ≤ U := abs_le.mpr (hGrid ha)
  have haNear : |d n-a| < η := hda.trans_lt hWidth
  have hqNear : |q n-1| < η := by simpa only [Real.dist_eq] using hScale
  have hBnd := norm_sub_factorialTest_le (μ n) (E n) (ρ n) (ρ n) (ε/(2*B))
    hT (hG a).continuous.measurable hH.continuous.measurable
    (fun v => hBF _) (fun v => hBF _) hBH
    (fun v => hηBump (q n) (d n) a hqNear (hShift.trans hMU) ha' haNear _)
  have hBnd' : ‖factorialTest (μ n) (E n) (ρ n) T-factorialTest (μ n) (E n) (ρ n) (G a)‖ ≤ ε/2 :=
    hBnd.trans ((mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (by field_simp [hB.ne']))
  rw [dist_zero_right]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (factorialTest (μ n) (E n) (ρ n) (G a)) _).trans_lt (by
    have h := add_lt_add_of_le_of_lt hBnd' (hMany a ha)
    linarith only [h])

end LevyProbe
