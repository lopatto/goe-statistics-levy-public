module

public import Gaussian.GOEEmpiricalResolventMeasure
public import Gaussian.GOECDFWeightedResolvent
public import Gaussian.ShiftExpectationBounds

/-! GOE CDF discrepancy supplies each of the three loop-equation error terms. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

private theorem norm_integral_sub_le_twice_bound
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : ℝ → ℂ} {A : ℝ} (h : ∀ x, ‖g x‖ ≤ A) :
    ‖(∫ x, g x ∂μ) - (∫ x, g x ∂ν)‖ ≤ 2 * A := by
  have hb (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : ‖∫ x, g x ∂ρ‖ ≤ A := by
    simpa only [integral_const, probReal_univ, one_smul] using
      norm_integral_le_of_norm_le (integrable_const (μ := ρ) A) (ae_of_all _ h)
  exact (norm_sub_le _ _).trans (by linarith only [hb μ, hb ν])

/-- The good CDF event controls the first and second Stieltjes powers
and the weighted response, with explicit treatment of the exceptional event. -/
theorem goe_characteristic_discrepancy_inputs
    {n : ℕ} (hn : 0 < n) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ w ∈ G, ∀ u : ℝ,
      |(empiricalSpectralMeasure w).real (Iic u) - goeSemicircleMeasure.real (Iic u)| ≤ δ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    {C₁ : ℝ} (hC₁ : ∀ x, |deriv f x| ≤ C₁)
    (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    let c := |η|⁻¹
    let p := (goe n).real Gᶜ
    let L₁ := ∫ x, |deriv f x|
    let L₂ := ∫ x, |deriv (deriv f) x|
    let m (w : UpperEntries n) := traceResolvent w E η - goeSemicircleStieltjes E η
    let v (w : UpperEntries n) := normalizedResolventSquareTrace w E η - goeSemicirclePoleSq E η
    let q (w : UpperEntries n) :=
      weightedEmpiricalStieltjes (fun x => Complex.ofReal (deriv f x)) w E η -
        goeSemicircleWeightedStieltjes f E η
    ((∫ w, ‖m w‖ ∂goe n) ≤ δ * Real.pi * c + (2*c)*p) ∧
    ((∫ w, ‖m w‖^2 ∂goe n) ≤ (δ * Real.pi * c)^2 + (2*c)^2*p) ∧
    ((∫ w, ‖v w‖ ∂goe n) ≤ δ * (2 * Real.pi * c^2) + (2*c^2)*p) ∧
    ((∫ w, ‖q w‖ ∂goe n) ≤ δ * (L₂*c+L₁*c^2) + (2*C₁*c)*p) := by
  intro c p L₁ L₂ m v q
  letI : NeZero n := ⟨hn.ne'⟩
  have hC₁₀ : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hc : 0 ≤ c := inv_nonneg.mpr (abs_nonneg _)
  have hR (x : ℝ) : ‖helfferScalarResolvent x E η‖ ≤ c :=
    norm_helfferScalarResolvent_le_inv_height x E hη
  have hR₂ (x : ℝ) : ‖helfferScalarResolvent x E η^2‖ ≤ c^2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hR x) 2
  have hAllM (w : UpperEntries n) : ‖m w‖ ≤ 2*c := by
    unfold m
    rw [traceResolvent_eq_integral_empiricalPole, goeSemicircleStieltjes_eq_integral_semicirclePole]
    exact norm_integral_sub_le_twice_bound hR
  have hAllV (w : UpperEntries n) : ‖v w‖ ≤ 2*c^2 := by
    unfold v goeSemicirclePoleSq
    rw [normalizedResolventSquareTrace_eq_integral_empiricalPoleSq]
    exact norm_integral_sub_le_twice_bound hR₂
  have hAllQ (w : UpperEntries n) : ‖q w‖ ≤ 2*C₁*c := by
    unfold q
    rw [weightedEmpiricalStieltjes_eq_integral_empiricalWeightedPole,
      goeSemicircleWeightedStieltjes_eq_integral_semicircleWeightedPole, mul_assoc]
    apply norm_integral_sub_le_twice_bound
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hC₁ x) (hR x) (norm_nonneg _) hC₁₀
  have hGoodM (w : UpperEntries n) (hw : w ∈ G) : ‖m w‖ ≤ δ*Real.pi*c := by
    unfold m
    rw [traceResolvent_eq_integral_empiricalPole, goeSemicircleStieltjes_eq_integral_semicirclePole]
    have h := norm_integral_helfferPolePow_sub_le_of_uniform_cdf_discrepancy E hη
      (k := 1) le_rfl (hδ w hw)
    simpa only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, div_eq_mul_inv,
      mul_assoc, c] using h
  have hGoodV (w : UpperEntries n) (hw : w ∈ G) : ‖v w‖ ≤ δ * (2*Real.pi*c^2) := by
    unfold v goeSemicirclePoleSq
    rw [normalizedResolventSquareTrace_eq_integral_empiricalPoleSq]
    have h := norm_integral_helfferPolePow_sub_le_of_uniform_cdf_discrepancy E hη
      (k := 2) (by norm_num) (hδ w hw)
    refine h.trans_eq ?_
    norm_num only [Nat.cast_ofNat, show 2-1=1 by norm_num, pow_one, div_eq_mul_inv]
    dsimp only [c]
    ring
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2
  have hL₁ : Integrable (fun x => |deriv f x|) :=
    hf'.continuous.abs.integrable_of_hasCompactSupport (hfs.deriv.comp_left abs_zero)
  have hL₂ : Integrable (fun x => |deriv (deriv f) x|) :=
    hf'.continuous_deriv_one.abs.integrable_of_hasCompactSupport (hfs.deriv.deriv.comp_left abs_zero)
  have hGoodQ (w : UpperEntries n) (hw : w ∈ G) : ‖q w‖ ≤ δ*(L₂*c+L₁*c^2) := by
    unfold q
    rw [weightedEmpiricalStieltjes_eq_integral_empiricalWeightedPole,
      goeSemicircleWeightedStieltjes_eq_integral_semicircleWeightedPole]
    let d := shiftWeightedPoleDerivative f E η
    have hD : Integrable (fun x => δ * ‖d x‖) :=
      (integrable_shiftWeightedPoleDerivative hf hfs E hη).norm.const_mul δ
    refine (norm_integral_shiftWeightedPole_sub_le_of_cdf_discrepancy hf hfs E hη
      (hδ w hw) hD).trans ?_
    calc
      _ ≤ ∫ x, δ * (|deriv (deriv f) x| * c + |deriv f x| * c^2) := by
        refine integral_mono hD (((hL₂.mul_const c).add (hL₁.mul_const (c^2))).const_mul δ) fun x => ?_
        apply mul_le_mul_of_nonneg_left _ hδ₀
        refine (norm_shiftWeightedPoleDerivative_le f E η x).trans (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left (hR x) (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hR x) 2) (abs_nonneg _)
      _ = _ := by
        rw [integral_const_mul, integral_add (hL₂.mul_const c) (hL₁.mul_const (c^2)),
          integral_mul_const, integral_mul_const]
  have hMm : Measurable m := (measurable_traceResolvent_of_spectral n E η).sub_const _
  have hVm : Measurable v := (measurable_normalizedResolventSquareTrace n E η).sub_const _
  have hQm : Measurable q :=
    (measurable_weightedEmpiricalStieltjes
      (Complex.continuous_ofReal.comp hf'.continuous).measurable E η).sub_const _
  exact ⟨
    integral_le_of_nonneg_of_good_event hMm.norm (fun _ => norm_nonneg _) hG
      (by positivity) hGoodM hAllM,
    integral_le_of_nonneg_of_good_event (hMm.norm.pow_const 2) (fun _ => sq_nonneg _) hG
      (sq_nonneg _) (fun w hw => pow_le_pow_left₀ (norm_nonneg _) (hGoodM w hw) 2)
      (fun w => pow_le_pow_left₀ (norm_nonneg _) (hAllM w) 2),
    integral_le_of_nonneg_of_good_event hVm.norm (fun _ => norm_nonneg _) hG
      (by positivity) hGoodV hAllV,
    integral_le_of_nonneg_of_good_event hQm.norm (fun _ => norm_nonneg _) hG
      (mul_nonneg hδ₀ (add_nonneg
        (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hc)
        (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (sq_nonneg _)))) hGoodQ hAllQ⟩

end LevyProbe
