module

public import Gaussian.ShortRangeMaskedVariation
public import Gaussian.ShortRangeForcedStability
public import Gaussian.DysonCouplingProduct
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Uniform forced variation of the shortened Dyson paths in the initial label. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Interval NNReal

namespace LevyProbe

/-- LSY (3.63). On any compact interval of labels with continuous ordered shortened paths,
a derivative of the external force in the sup path norm gives a derivative of the entire
shortened path. It satisfies the forced reciprocal-square equation with the original mask. -/
theorem exists_shortRangeMaskedInterpolation_derivative {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin n → Finset (Fin n)) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    {N : ℝ} (hN : 0 ≤ N) {a b : ℝ} (hab : a ≤ b)
    {x₀ y₀ : Fin n → ℝ} {B : DysonWindowPath n T}
    {Z F : Icc a b → DysonWindowPath n T} (hZ : Continuous Z)
    (hSol : ∀ α, AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N)
      (dysonInterpolateInitial α.val x₀ y₀) (B+dysonWindowSignalPrimitive hT (F α)) (Z α))
    (hSep : ∀ α t, StrictMono (Z α t)) (α : Icc a b) {F' : DysonWindowPath n T}
    (hF' : HasDerivWithinAt (fun β : ℝ => F (projIcc a b hab β)) F' (Icc a b) α.val) :
    ∃ D : DysonWindowPath n T,
      HasDerivWithinAt (fun β : ℝ => Z (projIcc a b hab β)) D (Icc a b) α.val ∧
      D ⟨0,left_mem_Icc.2 hT⟩ = x₀-y₀ ∧
      ShortRangeForcedSolutionOn (fun t => shortRangeMaskedComparisonRate J N
        (extendDysonWindowPath hT (Z α) t) (extendDysonWindowPath hT (Z α) t))
        (extendDysonWindowPath hT F') (extendDysonWindowPath hT D) (Icc 0 T) := by
  let L := Icc a b
  let Q := Icc (0:ℝ) T
  let q := projIcc a b hab
  let z (β : L) := extendDysonWindowPath hT (Z β)
  let f := extendDysonWindowPath hT F'
  let d := x₀-y₀
  let R (β : L) (t : ℝ) := shortRangeMaskedComparisonRate J N (z β t) (z α t)
  let _ : CompactSpace L := isCompact_iff_compactSpace.1 isCompact_Icc
  let _ : CompactSpace Q := isCompact_iff_compactSpace.1 isCompact_Icc
  have hq (β : L) : q β.val = β := projIcc_of_mem _ β.property
  have hRateJoint : Continuous (fun p : L × Q => R p.1 p.2.val) := by
    have hEval : Continuous (fun p : L × Q => Z p.1 p.2) :=
      continuous_eval.comp ((hZ.comp continuous_fst).prodMk continuous_snd)
    have hEval' : Continuous (fun p : L × Q => Z α p.2) :=
      (Z α).continuous.comp continuous_snd
    have hEq : (fun p : L × Q => R p.1 p.2.val) =
        (fun p : L × Q => shortRangeMaskedComparisonRate J N (Z p.1 p.2) (Z α p.2)) := by
      funext p
      unfold R z
      rw [extendDysonWindowPath_of_mem hT _ p.2.property,extendDysonWindowPath_of_mem hT _ p.2.property]
    rw [hEq]
    exact continuous_shortRangeMaskedComparisonRate J N hEval hEval'
      (fun p => (hSep p.1 p.2).injective) (fun p => (hSep α p.2).injective)
  have hRate (β : L) (i j : Fin n) : ContinuousOn (fun t => R β t i j) (Icc 0 T) := by
    apply continuousOn_iff_continuous_domRestrict.2
    have hEval : Continuous (fun t : Q => R β t.val) := hRateJoint.comp
      (continuous_const.prodMk continuous_id)
    exact (continuous_apply j).comp ((continuous_apply i).comp hEval)
  have hSym (β : L) (t : ℝ) (_ : t ∈ Icc 0 T) (i j : Fin n) : R β t i j = R β t j i :=
    shortRangeMaskedComparisonRate_symm hJ N _ _ i j
  have hNonneg (β : L) (t : ℝ) (_ : t ∈ Icc 0 T) (i j : Fin n) : 0 ≤ R β t i j :=
    shortRangeMaskedComparisonRate_nonneg J hN (hSep β (projIcc 0 T hT t)).monotone
      (hSep α (projIcc 0 T hT t)).monotone i j
  have hf : Continuous f := continuous_extendDysonWindowPath hT F'
  obtain ⟨w,hw₀,hw⟩ := exists_shortRangeForcedSolutionOn hT (hRate α) hf.continuousOn d
  let D : DysonWindowPath n T := ⟨fun t => w t.val,
    continuousOn_iff_continuous_domRestrict.1 hw.continuousOn⟩
  have hW (t : ℝ) (ht : t ∈ Icc 0 T) : extendDysonWindowPath hT D t = w t := by
    rw [extendDysonWindowPath_of_mem hT D ht]
    rfl
  have hD : ShortRangeForcedSolutionOn (R α) f (extendDysonWindowPath hT D) (Icc 0 T) := by
    intro t ht
    rw [hW t ht]
    exact (hw t ht).congr_of_mem hW ht
  refine ⟨D,?_,hw₀,hD⟩
  apply hasDerivWithinAt_iff_tendsto_slope.2
  apply Metric.tendsto_nhds.2
  intro η hη
  let M := ‖D‖
  let K := (2*(n:ℝ))*M+1
  let ε := η/(T*K+1)
  have hK : 0 ≤ K := by unfold K M; positivity
  have hDen : 0 < T*K+1 := by positivity
  have hε : 0 < ε := div_pos hη hDen
  have hSmall : T*(K*ε) < η := by
    have he : ε*(T*K+1) = η := by unfold ε; field_simp
    nlinarith only [he,hε]
  have hU := CompactSpace.uniformContinuous_of_continuous hRateJoint
  obtain ⟨ρ,hρ,hmod⟩ := Metric.uniformContinuous_iff.1 hU ε hε
  let ℒ := 𝓝[L \ {α.val}] α.val
  have hqLim : Tendsto q ℒ (𝓝 α) := by
    have hc : Continuous q := continuous_projIcc
    have h := hc.continuousAt (x:=α.val)
    change Tendsto q (𝓝 α.val) (𝓝 (q α.val)) at h
    rw [hq α] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hNear : ∀ᶠ β in ℒ, dist (q β) α < ρ := Metric.tendsto_nhds.1 hqLim ρ hρ
  have hNearF := Metric.tendsto_nhds.1 (hasDerivWithinAt_iff_tendsto_slope.1 hF') ε hε
  filter_upwards [hNear,hNearF,show ∀ᶠ β in ℒ, β ∈ L \ {α.val} from self_mem_nhdsWithin] with β hβ hFβ hbMem
  let β' : L := ⟨β,hbMem.1⟩
  let c := (β-α.val)⁻¹
  let X := slope (fun β : ℝ => Z (q β)) α.val β
  let G := slope (fun β : ℝ => F (q β)) α.val β
  have h' : q β = β' := hq β'
  have hne : β-α.val ≠ 0 := sub_ne_zero.2 (fun h => hbMem.2 (mem_singleton_iff.2 h))
  have hX (t : ℝ) : extendDysonWindowPath hT X t = c • (z β' t-z α t) := by
    unfold X
    rw [slope_def_module,h',hq α]
    rfl
  have hG (t : ℝ) : extendDysonWindowPath hT G t =
      c • (extendDysonWindowPath hT (F β') t - extendDysonWindowPath hT (F α) t) := by
    unfold G
    rw [slope_def_module,h',hq α]
    rfl
  have hXsol : ShortRangeForcedSolutionOn (R β') (extendDysonWindowPath hT G)
      (extendDysonWindowPath hT X) (Icc 0 T) := by
    have h := (hSol β').shortRangeMasked_difference hT J N (hSol α)
      (fun t => (hSep β' t).injective) (fun t => (hSep α t).injective)
    have hv := h.const_smul c
    have hEx : extendDysonWindowPath hT X = fun t => c • (z β' t-z α t) := funext hX
    have hEg : extendDysonWindowPath hT G = fun t => c • (extendDysonWindowPath hT (F β') t -
        extendDysonWindowPath hT (F α) t) := funext hG
    rw [hEx,hEg]
    exact hv
  have hX₀ : extendDysonWindowPath hT X 0 = w 0 := by
    have h0 := left_mem_Icc.2 hT
    have hz (θ : L) : z θ 0 = dysonInterpolateInitial θ.val x₀ y₀ := by
      unfold z
      rw [extendDysonWindowPath_of_mem hT _ h0]
      exact (hSol θ).initial
    rw [hX 0,hz β',hz α,hw₀]
    have hEq : dysonInterpolateInitial β x₀ y₀ - dysonInterpolateInitial α.val x₀ y₀ = (β-α.val) • d := by
      funext i
      change (β*x₀ i+(1-β)*y₀ i)-(α.val*x₀ i+(1-α.val)*y₀ i) = (β-α.val)*(x₀ i-y₀ i)
      ring
    change c • (dysonInterpolateInitial β x₀ y₀-dysonInterpolateInitial α.val x₀ y₀) = d
    rw [hEq]
    exact inv_smul_smul₀ hne d
  have hRateClose (t : ℝ) (ht : t ∈ Icc 0 T) (i j : Fin n) :
      ‖R β' t i j-R α t i j‖ ≤ ε := by
    let p : L × Q := ⟨β',⟨t,ht⟩⟩
    let q' : L × Q := ⟨α,⟨t,ht⟩⟩
    have hp : dist p q' < ρ := by
      change max (dist β' α) (dist (⟨t,ht⟩ : Q) ⟨t,ht⟩) < ρ
      rw [dist_self,max_eq_left dist_nonneg]
      rwa [h'] at hβ
    have hh := hmod hp
    rw [dist_eq_norm] at hh
    have hNorm : ‖R β' t-R α t‖ < ε := hh
    exact (norm_le_pi_norm ((R β' t-R α t) i) j).trans
      ((norm_le_pi_norm (R β' t-R α t) i).trans hNorm.le)
  have hForClose (t : ℝ) : ‖extendDysonWindowPath hT G t-f t‖ ≤ ε := by
    have hBnd : ‖G-F'‖ < ε := by simpa only [dist_eq_norm] using hFβ
    exact ((ContinuousMap.norm_coe_le_norm (G-F') (projIcc 0 T hT t))).trans hBnd.le
  have hEr (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖shortRangeGenerator (fun i j => R β' t i j-R α t i j) (w t) +
        (extendDysonWindowPath hT G t-f t)‖ ≤ K*ε := by
    have hWb : ‖w t‖ ≤ M := ContinuousMap.norm_coe_le_norm D ⟨t,ht⟩
    calc
      _ ≤ ‖shortRangeGenerator (fun i j => R β' t i j-R α t i j) (w t)‖+ε :=
        (norm_add_le ..).trans (add_le_add le_rfl (hForClose t))
      _ ≤ (2*(n:ℝ)*ε)*M+ε := by
        apply add_le_add _ le_rfl
        have h := norm_shortRangeGenerator_le_of_rate_bound hε.le (hRateClose t ht) (w t)
        rw [Fintype.card_fin] at h
        exact h.trans (mul_le_mul_of_nonneg_left hWb (by positivity))
      _ = _ := by unfold K; ring
  have hDist : ‖X-D‖ ≤ T*(K*ε) := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    have h := hXsol.norm_sub_le_of_perturbation hT hw hX₀ (hRate β') (hRate α)
      (hSym β') (hNonneg β') (continuous_extendDysonWindowPath hT G).continuousOn hf.continuousOn
      (by positivity : 0 ≤ K*ε) hEr t.property
    change ‖extendDysonWindowPath hT X t.val-w t.val‖ ≤ (t.val-0)*(K*ε) at h
    rw [extendDysonWindowPath_of_mem hT X t.property,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right t.property.2 (by positivity))
  change dist X D < η
  rw [dist_eq_norm]
  exact hDist.trans_lt hSmall

end LevyProbe
