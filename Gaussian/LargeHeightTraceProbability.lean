module

public import Gaussian.LargeHeightTraceMean
public import Gaussian.GaussianTraceConcentration
import Gaussian.GOEConditioning
import Gaussian.SmoothTraceResolvent
import Local.BulkSpectralVariation

/-! The sharp trace bound at a deterministic energy and large height. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- In the large-height region the Gaussian trace has a microscopic
mean error and a Gaussian fluctuation bound centered at the physical branch. -/
theorem exists_measureReal_gaussianFrom_traceResponse_largeHeight_le {H : ℝ}
    (hH : 0 < H) :
    ∃ K > 0, ∀ {n : ℕ}, 0 < n → ∀ (u : UpperEntries n),
      (∀ i j, i ≠ j → symmetricFill u i j = 0) → ∀ {s E η U : ℝ},
      0 < s → s ≤ H^2/2 → H ≤ η → 1 ≤ (n : ℝ)*η → 0 ≤ U →
      (gaussianFrom u s).real {x | (U+K)/((n : ℝ)*η) ≤
        ‖traceResolvent x E η-freeStieltjes u s E η‖} ≤
      4*Real.exp (-U^2/(2*Real.pi^2)) := by
  obtain ⟨K,hK,hmean⟩ := exists_integral_norm_traceResponse_le_largeHeight hH
  refine ⟨K,hK,?_⟩
  intro n hn u hDiag s E η U hs hsSmall hheight hNη hU
  let μ := gaussianFrom u s
  let m := freeStieltjes u s E η
  let T := fun x : UpperEntries n => traceResolvent x E η
  let M := ∫ y, T y ∂μ
  let N := (n : ℝ)
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hη : 0 < η := hH.trans_le hheight
  have hDen : 0 < N*η := mul_pos hN hη
  have hT : Integrable T μ :=
    (integrable_const η⁻¹).mono'
      (contDiff_traceResolvent (n := n) E η hη.ne').continuous.aestronglyMeasurable
      (ae_of_all _ fun x => norm_traceResolvent_le_inv_height hn x E η hη)
  have hM : ‖M-m‖ ≤ K/(N*η) := by
    have h := norm_integral_le_integral_norm (μ := μ) (fun x => T x-m)
    rw [integral_sub hT (integrable_const m),integral_const,probReal_univ,one_smul] at h
    exact h.trans (hmean hn u hDiag hs.le hsSmall hheight hNη)
  have hSub : {x | (U+K)/(N*η) ≤ ‖T x-m‖} ⊆ {x | U/(N*η) ≤ ‖T x-M‖} := by
    intro x hx
    change (U+K)/(N*η) ≤ ‖T x-m‖ at hx
    change U/(N*η) ≤ ‖T x-M‖
    have hh := norm_add_le (T x-M) (M-m)
    rw [show (T x-M)+(M-m)=T x-m by ring] at hh
    rw [add_div] at hx
    linarith only [hh,hx,hM]
  have h := measureReal_gaussianFrom_norm_traceResolvent_sub_integral_ge_le
    hn u (E := E) hs hη (div_nonneg hU hDen.le)
  change μ.real {x | (U+K)/(N*η) ≤ ‖T x-m‖} ≤ _
  refine (measureReal_mono hSub).trans (h.trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hScale : -((n : ℝ)^2*η^4*(U/(N*η))^2)/(4*Real.pi^2*s) =
      -(η^2*U^2)/(4*Real.pi^2*s) := by
    unfold N
    field_simp [hN.ne',hη.ne',hs.ne',Real.pi_pos.ne']
    <;> ring
  rw [hScale]
  rw [neg_div,neg_div]
  apply neg_le_neg
  have hS : 2*s ≤ η^2 := by
    have h := pow_le_pow_left₀ hH.le hheight 2
    linarith only [h,hsSmall]
  apply (div_le_div_iff₀ (by positivity : 0 < 2*Real.pi^2)
    (by positivity : 0 < 4*Real.pi^2*s)).mpr
  have h := mul_le_mul_of_nonneg_right hS (sq_nonneg U)
  convert mul_le_mul_of_nonneg_right h (show 0 ≤ 2*Real.pi^2 by positivity) using 1
  · ring

end LevyProbe
