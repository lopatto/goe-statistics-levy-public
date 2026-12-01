module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-! A jointly continuous pointwise derivative yields a derivative in the compact path norm. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Interval

namespace LevyProbe

/-- Uniformity over a compact time carrier follows from joint continuity of the pointwise
label derivative. No separate sup-norm derivative hypothesis is needed. -/
theorem hasDerivWithinAt_continuousPath_of_pointwise {K E : Type*}
    [MetricSpace K] [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b α : ℝ} {Z D : ℝ → C(K,E)} (hα : α ∈ Icc a b)
    (hDeriv : ∀ β ∈ Icc a b, ∀ t, HasDerivWithinAt (fun s => Z s t) (D β t) (Icc a b) β)
    (hCont : Continuous (fun p : Icc a b × K => D p.1.val p.2)) :
    HasDerivWithinAt Z (D α) (Icc a b) α := by
  let J := Icc a b
  let _ : CompactSpace J := isCompact_iff_compactSpace.1 isCompact_Icc
  have hUC := CompactSpace.uniformContinuous_of_continuous hCont
  apply hasDerivWithinAt_iff_tendsto_slope.2
  apply Metric.tendsto_nhds.2
  intro η hη
  let ε := η/2
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨δ,hδ,hMod⟩ := Metric.uniformContinuous_iff.1 hUC ε hε
  have hBall : ∀ᶠ β in 𝓝 α, dist β α < δ := Metric.ball_mem_nhds α hδ
  have hNear : ∀ᶠ β in 𝓝[J \ {α}] α, dist β α < δ :=
    hBall.filter_mono nhdsWithin_le_nhds
  filter_upwards [hNear,show ∀ᶠ β in 𝓝[J \ {α}] α, β ∈ J \ {α} from self_mem_nhdsWithin] with β hβ hMem
  have hNe : β-α ≠ 0 := sub_ne_zero.2 fun e => hMem.2 (mem_singleton_iff.2 e)
  have hSub : uIcc α β ⊆ Icc a b := uIcc_subset_Icc hα hMem.1
  have hCoeff (u : ℝ) (hu : u ∈ uIcc α β) (t : K) : ‖D u t-D α t‖ ≤ ε := by
    let p : J × K := ⟨⟨u,hSub hu⟩,t⟩
    let q : J × K := ⟨⟨α,hα⟩,t⟩
    have hClose : dist p q < δ := by
      change max (dist u α) (dist t t) < δ
      rw [dist_self,max_eq_left dist_nonneg]
      rw [dist_comm] at hβ ⊢
      exact (Real.dist_left_le_of_mem_uIcc hu).trans_lt hβ
    exact le_of_lt (by simpa only [dist_eq_norm] using hMod hClose)
  have hSlope : ‖slope Z α β-D α‖ ≤ ε := by
    apply (ContinuousMap.norm_le _ hε.le).2
    intro t
    let f (u : ℝ) := Z u t-Z α t-(u-α) • D α t
    let df (u : ℝ) := D u t-D α t
    have hf (u : ℝ) (hu : u ∈ uIcc α β) : HasDerivWithinAt f (df u) (uIcc α β) u := by
      have h1 := ((hDeriv u (hSub hu) t).mono hSub).sub_const (Z α t)
      have h2 : HasDerivWithinAt (fun y : ℝ => (y-α) • D α t) (D α t) (uIcc α β) u := by
        simpa only [id_eq,one_smul] using
          (((hasDerivAt_id u).sub_const α).smul_const (D α t)).hasDerivWithinAt (s:=uIcc α β)
      exact h1.sub h2
    have hM := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf (fun u hu => hCoeff u hu t)
      (convex_uIcc α β) (left_mem_uIcc : α ∈ uIcc α β) (right_mem_uIcc : β ∈ uIcc α β)
    have hV : (slope Z α β-D α) t = (β-α)⁻¹ • (f β-f α) := by
      rw [slope_def_module]
      change (β-α)⁻¹ • (Z β t-Z α t)-D α t = (β-α)⁻¹ • (f β-f α)
      unfold f
      rw [sub_self α,zero_smul,sub_self (Z α t),sub_zero,sub_zero]
      rw [smul_sub (β-α)⁻¹ (Z β t-Z α t) ((β-α) • D α t),inv_smul_smul₀ hNe]
    rw [hV,norm_smul]
    calc
      _ ≤ ‖(β-α)⁻¹‖ * (ε*‖β-α‖) := mul_le_mul_of_nonneg_left hM (norm_nonneg _)
      _ = ε := by
        rw [norm_inv]
        field_simp [norm_ne_zero_iff.2 hNe]
  rw [dist_eq_norm]
  exact hSlope.trans_lt (by unfold ε; linarith)

end LevyProbe
