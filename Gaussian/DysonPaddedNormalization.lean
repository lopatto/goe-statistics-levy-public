module

public import Gaussian.DysonCommonSignal
public import Mathlib.Probability.BrownianMotion.Basic

/-! Appendix C: both noise and drift retain the original native normalization.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval NNReal

namespace LevyProbe

/-- A full reciprocal drift can use the original number of particles in its
normalization even when its rank set includes auxiliary particles. -/
def dysonNativeNormalizedRepulsion {m : ℕ} (N : ℝ) (u : Fin m → ℝ) (i : Fin m) : ℝ :=
  N⁻¹*∑ j ∈ Finset.univ.erase i, (u i-u j)⁻¹

theorem dysonNativeNormalizedRepulsion_card {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    dysonNativeNormalizedRepulsion (m:ℝ) u i = dysonRepulsion u i := rfl

/-- Speeding an `m`-dimensional normalized Dyson path by `m/N` gives
exactly the desired reciprocal coefficient `1/N` in its integral equation. -/
theorem DysonPathOn.integral_eq_native_normalization {m : ℕ} (hm : 0 < m)
    {N T : ℝ} (hN : 0 < N) {B X : ℝ → Fin m → ℝ} :
    let c := (m:ℝ)/N
    DysonPathOn (c*T) B X →
    ∀ t ∈ Icc (0:ℝ) T, ∀ i, X (c*t) i = X 0 i+B (c*t) i+
      ∫ v in (0:ℝ)..t, dysonNativeNormalizedRepulsion N (X (c*v)) i := by
  intro c hX t ht i
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hc : 0 < c := div_pos hm' hN
  have ht' : c*t ∈ Icc (0:ℝ) (c*T) :=
    ⟨mul_nonneg hc.le ht.1,mul_le_mul_of_nonneg_left ht.2 hc.le⟩
  have hEq (u : Fin m → ℝ) : dysonNativeNormalizedRepulsion N u i = c*dysonRepulsion u i := by
    unfold dysonNativeNormalizedRepulsion dysonRepulsion c
    field_simp [hN.ne',hm'.ne']
  rw [hX.integral_eq (c*t) ht' i]
  congr 1
  simp_rw [hEq]
  rw [intervalIntegral.integral_const_mul]
  change (∫ v in (0:ℝ)..c*t, dysonRepulsion (X v) i) =
    c • ∫ v in (0:ℝ)..t, dysonRepulsion (X (c*v)) i
  simpa only [mul_zero] using (intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=t)
    (fun v => dysonRepulsion (X v) i) c).symm

/-- The same clock change gives precisely the native noise coefficient
`sqrt (2/N)` times a standard Brownian motion. Path-coordinate independence is
preserved under the deterministic dilation. -/
theorem exists_dysonNativeNormalizedBrownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 0 < m) {N : ℝ} (hN : 0 < N) {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i, IsBrownianReal (W i) P)
    (hInd : iIndepFun (fun i ω t => W i t ω) P) :
    let c : ℝ≥0 := ⟨(m:ℝ)/N,by positivity⟩
    ∃ V : Fin m → ℝ≥0 → Ω → ℝ,
      (∀ i, IsBrownianReal (V i) P) ∧
      iIndepFun (fun i ω t => V i t ω) P ∧
      ∀ i t ω, Real.sqrt (2/(m:ℝ))*W i (c*t) ω = Real.sqrt (2/N)*V i t ω := by
  intro c
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hc : 0 < (c:ℝ) := div_pos hm' hN
  have hc' : c ≠ 0 := (NNReal.coe_pos.mp hc).ne'
  let transform (f : ℝ≥0 → ℝ) (t : ℝ≥0) := (Real.sqrt (c:ℝ))⁻¹*f (c*t)
  let V (i : Fin m) (t : ℝ≥0) (ω : Ω) := transform (fun u => W i u ω) t
  have hMap : Measurable transform := Measurable.of_eval fun t =>
    measurable_const.mul (measurable_pi_apply (c*t))
  refine ⟨V,fun i => (hW i).smul hc',hInd.comp (fun _ => transform) (fun _ => hMap),?_⟩
  have hScale : Real.sqrt (2/N)*(Real.sqrt (c:ℝ))⁻¹ = Real.sqrt (2/(m:ℝ)) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
    rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 2/N),
      Real.sq_sqrt hc.le,Real.sq_sqrt (by positivity : 0 ≤ 2/(m:ℝ))]
    change (2/N)*(((m:ℝ)/N)⁻¹) = _
    field_simp [hN.ne',hm'.ne']
  intro i t ω
  change Real.sqrt (2/(m:ℝ))*W i (c*t) ω =
    Real.sqrt (2/N)*((Real.sqrt (c:ℝ))⁻¹*W i (c*t) ω)
  rw [← mul_assoc,hScale]

end LevyProbe
