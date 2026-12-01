module

public import Gaussian.DysonPaddedNormalizedWindow
public import Gaussian.BrownianMeasurePreserving

/-! The normalized padded signal is an actual independent vector Brownian motion. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- Brownian scaling in physical clock notation. -/
theorem isBrownianReal_sqrt_mul_time_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {a : ℝ≥0} (ha : a ≠ 0) :
    IsBrownianReal (fun t p => Real.sqrt (a:ℝ)*W (t/a) p) P := by
  have h := hW.smul (c:=a⁻¹) (inv_ne_zero ha)
  simpa only [NNReal.coe_inv,Real.sqrt_inv,inv_inv,div_eq_mul_inv,mul_comm a⁻¹] using h

namespace DysonPaddedPairWindow

/-- The canonical signal after dimension normalization has independent
standard Brownian coordinates at exact strength `√(2/(2N-1))`. -/
theorem exists_normalizedBrownian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : Measure (DysonPaddedBrownianSamples n)} {T : ℝ≥0}
    {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}
    (R : DysonPaddedPairWindow P Q T center outer gap d) :
    ∃ W : Fin (2*n+1) → ℝ≥0 → DysonPaddedBrownianSamples n → ℝ,
      (∀ i, IsBrownianReal (W i) Q) ∧
      iIndepFun (fun i p t => W i t p) Q ∧
      ∀ᵐ p ∂Q, ∀ (u : Icc (0:ℝ) (normalizedHorizon n T)) i,
        R.normalizedSignal p u i = Real.sqrt (2/((2*n+1:ℕ):ℝ))*W i u.val.toNNReal p := by
  let κ := dysonPaddedEnergyScale n
  let ha := dysonPaddedEnergyScale_pos n
  let a : ℝ≥0 := ⟨κ,ha.le⟩
  let m := ((2*n+1:ℕ):ℝ)
  let N := ((n+1:ℕ):ℝ)
  let c := dysonPaddedClockRatio n
  let transform (f : ℝ≥0 → ℝ) (t : ℝ≥0) := Real.sqrt (a:ℝ)*f (t/a)
  let W (i : Fin (2*n+1)) (t : ℝ≥0) (p : DysonPaddedBrownianSamples n) :=
    transform (fun v => R.nativeBrownian i v p) t
  have ha₀ : a ≠ 0 := (NNReal.coe_pos.mp (show 0 < (a:ℝ) from ha)).ne'
  have hTrans : Measurable transform := Measurable.of_eval fun u =>
    measurable_const.mul (measurable_pi_apply (u/a))
  refine ⟨W,fun i => isBrownianReal_sqrt_mul_time_div (R.nativeBrownian_law i) ha₀,
    R.nativeBrownian_independent.comp (fun _ => transform) (fun _ => hTrans),?_⟩
  have hScale : κ*Real.sqrt (2/N) = Real.sqrt (2/m)*Real.sqrt (a:ℝ) := by
    have hN : 0 < N := by dsimp [N]; positivity
    have hm : 0 < m := by dsimp [m]; positivity
    apply (sq_eq_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2/N),
      Real.sq_sqrt (by positivity : 0 ≤ 2/m),Real.sq_sqrt (NNReal.coe_nonneg a)]
    change κ^2*(2/N)=2/m*κ
    rw [show κ=N/m from rfl]
    field_simp
  filter_upwards [R.native_signal] with p hp
  intro u i
  let t : Icc (0:ℝ) (T:ℝ) :=
    ⟨u.val/κ,div_nonneg u.property.1 ha.le,(div_le_iff₀ ha).2 (by
      exact u.property.2.trans_eq ((normalizedHorizon_eq n T).trans (mul_comm _ _)))⟩
  let v : Icc (0:ℝ) ((c*T:ℝ≥0):ℝ) := dysonWindowClockMap (c:ℝ) (NNReal.coe_nonneg c) t
  have hV : v.val = u.val/κ^2 := by
    change (c:ℝ)*(u.val/κ) = u.val/κ^2
    calc
      _ = κ*(c:ℝ)*(u.val/κ^2) := by field_simp
      _ = _ := by rw [dysonPaddedEnergyScale_mul_clock,one_mul]
  have hNN : t.val.toNNReal = u.val.toNNReal/a := by
    apply NNReal.eq
    rw [NNReal.coe_div,Real.coe_toNNReal _ t.property.1,Real.coe_toNNReal _ u.property.1]
    rfl
  have hObs : R.signal p v i = Real.sqrt (2/N)*R.nativeBrownian i t.val.toNNReal p := hp t i
  have hEq : R.normalizedSignal p u i = κ*R.signal p v i := by
    let u' : Icc (0:ℝ) (κ^2*((c*T:ℝ≥0):ℝ)) := u
    have hκ : 0 < κ^2 := by positivity
    let v' : Icc (0:ℝ) ((c*T:ℝ≥0):ℝ) :=
      ⟨u'.val/κ^2,div_nonneg u'.property.1 hκ.le,(div_le_iff₀ hκ).2 (by
        simpa only [mul_comm ((c*T:ℝ≥0):ℝ)] using u'.property.2)⟩
    have hTime : v' = v := Subtype.ext (show v'.val = v.val from hV.symm)
    change dysonWindowDilation κ ha (R.signal p) u' i = κ*R.signal p v i
    exact (dysonWindowDilation_apply κ ha (R.signal p) u' i).trans
      (congrArg (fun q : Icc (0:ℝ) ((c*T:ℝ≥0):ℝ) => κ*R.signal p q i) hTime)
  rw [hEq,hObs,hNN,← mul_assoc,hScale,mul_assoc]

end DysonPaddedPairWindow
end LevyProbe
