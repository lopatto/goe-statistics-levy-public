module

public import Gaussian.ShortRangeShiftedPrimitiveVariation
public import Gaussian.ShortRangeForcedWindowStability
public import Gaussian.DysonCouplingProduct

/-! The shortened path variation only needs a derivative of its additive forcing primitive. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace LevyProbe

/-- The derivative of the shortened path is obtained by adding the derivative of the
driving primitive to an ordinary forced solution. The latter's forcing is the
comparison generator applied to that continuous primitive. -/
theorem exists_shortRangeMaskedInterpolation_derivative_of_primitive
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (J : Fin n → Finset (Fin n))
    (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j) {N : ℝ} (hN : 0 ≤ N)
    {a b : ℝ} (hab : a ≤ b) {x y : Fin n → ℝ} {B : DysonWindowPath n T}
    {Z W : Icc a b → DysonWindowPath n T} (hZ : Continuous Z)
    (hW₀ : ∀ β, W β ⟨0,left_mem_Icc.2 hT⟩ = 0)
    (hSol : ∀ β, AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N)
      (dysonInterpolateInitial β.val x y) (B+W β) (Z β))
    (hSep : ∀ β t, StrictMono (Z β t)) (α : Icc a b)
    {Φ : DysonWindowPath n T} (hΦ₀ : Φ ⟨0,left_mem_Icc.2 hT⟩ = 0)
    (hΦ : HasDerivWithinAt (fun β : ℝ => W (projIcc a b hab β)) Φ (Icc a b) α.val) :
    ∃ D : DysonWindowPath n T,
      HasDerivWithinAt (fun β : ℝ => Z (projIcc a b hab β)) D (Icc a b) α.val ∧
      D ⟨0,left_mem_Icc.2 hT⟩ = x-y ∧
      ShortRangeForcedSolutionOn
        (fun t => shortRangeMaskedComparisonRate J N
          (extendDysonWindowPath hT (Z α) t) (extendDysonWindowPath hT (Z α) t))
        (fun t => shortRangeGenerator (shortRangeMaskedComparisonRate J N
          (extendDysonWindowPath hT (Z α) t) (extendDysonWindowPath hT (Z α) t))
            (extendDysonWindowPath hT Φ t))
        (extendDysonWindowPath hT (D-Φ)) (Icc 0 T) := by
  let A := Icc a b
  let Q := Icc (0:ℝ) T
  let q := projIcc a b hab
  let z (β : A) := extendDysonWindowPath hT (Z β)
  let w (β : A) := extendDysonWindowPath hT (W β)
  let R (β : A) (t : Q) := shortRangeMaskedComparisonRate J N (Z β t) (Z α t)
  let d := x-y
  have hq : q α.val = α := projIcc_of_mem _ α.property
  have hR : Continuous (fun p : A × Q => R p.1 p.2) := by
    have hEval : Continuous (fun p : A × Q => Z p.1 p.2) :=
      continuous_eval.comp ((hZ.comp continuous_fst).prodMk continuous_snd)
    exact continuous_shortRangeMaskedComparisonRate J N hEval
      ((Z α).continuous.comp continuous_snd) (fun p => (hSep p.1 p.2).injective)
      (fun p => (hSep α p.2).injective)
  let rates (β : A) : ShortRangeWindowRates n T := ⟨R β,hR.comp (continuous_const.prodMk continuous_id)⟩
  have hcRates : Continuous rates := ContinuousMap.continuous_of_continuous_uncurry rates hR
  let R₀ := extendShortRangeWindowRates hT (rates α)
  let F₀ := shortRangeGeneratorPath (rates α) Φ
  let f₀ := extendDysonWindowPath hT F₀
  have hR₀ (i j : Fin n) : ContinuousOn (fun t => R₀ t i j) (Icc 0 T) :=
    ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_extendShortRangeWindowRates hT (rates α)))).continuousOn
  obtain ⟨v,hv₀,hv⟩ := exists_shortRangeForcedSolutionOn hT hR₀
    (continuous_extendDysonWindowPath hT F₀).continuousOn d
  let Y : DysonWindowPath n T := ⟨fun t => v t.val,
    continuousOn_iff_continuous_domRestrict.1 hv.continuousOn⟩
  have hY (t : ℝ) (ht : t ∈ Icc 0 T) : extendDysonWindowPath hT Y t = v t := by
    rw [extendDysonWindowPath_of_mem hT Y ht]
    rfl
  have hYsol : ShortRangeForcedSolutionOn R₀ f₀ (extendDysonWindowPath hT Y) (Icc 0 T) := by
    intro t ht
    rw [hY t ht]
    exact (hv t ht).congr_of_mem hY ht
  let D := Y+Φ
  let L := 𝓝[Icc a b \ {α.val}] α.val
  let H := slope (fun β : ℝ => W (q β)) α.val
  let U := slope (fun β : ℝ => Z (q β)) α.val
  let V (β : ℝ) := U β-H β
  let A' (β : ℝ) := rates (q β)
  let F (β : ℝ) := shortRangeGeneratorPath (A' β) (H β)
  have hHT : Tendsto H L (𝓝 Φ) := hasDerivWithinAt_iff_tendsto_slope.1 hΦ
  have hAT : Tendsto A' L (𝓝 (rates α)) := by
    have hqC : Continuous q := continuous_projIcc
    have h : Tendsto A' (𝓝 α.val) (𝓝 (rates (q α.val))) := (hcRates.comp hqC).continuousAt
    rw [hq] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hFT : Tendsto F L (𝓝 F₀) := by
    let G : ShortRangeWindowRates n T × DysonWindowPath n T → DysonWindowPath n T :=
      fun p => shortRangeGeneratorPath p.1 p.2
    have hG : Continuous G := continuous_shortRangeGeneratorPath
    have hp : Tendsto (fun β : ℝ => (A' β,H β)) L (𝓝 (rates α,Φ)) := hAT.prodMk_nhds hHT
    change Tendsto (G ∘ fun β : ℝ => (A' β,H β)) L (𝓝 (G (rates α,Φ)))
    exact Tendsto.comp (hG.tendsto (rates α,Φ)) hp
  have hEvent : ∀ᶠ β : ℝ in L,
      ShortRangeForcedSolutionOn (extendShortRangeWindowRates hT (A' β))
        (extendDysonWindowPath hT (F β)) (extendDysonWindowPath hT (V β)) (Icc 0 T) ∧
      extendDysonWindowPath hT (V β) 0 = extendDysonWindowPath hT Y 0 ∧
      (∀ t : Q, ∀ i j, A' β t i j = A' β t j i) ∧
      ∀ t : Q, ∀ i j, 0 ≤ A' β t i j := by
    filter_upwards [self_mem_nhdsWithin (s:=Icc a b \ {α.val}) (a:=α.val)] with β hβ
    let κ := (β-α.val)⁻¹
    let Rβ := extendShortRangeWindowRates hT (A' β)
    have hV (t : ℝ) : extendDysonWindowPath hT (V β) t =
        κ • (z (q β) t-z α t-(w (q β) t-w α t)) := by
      unfold V U H
      rw [slope_def_module,slope_def_module,hq]
      change κ • (z (q β) t-z α t)-κ • (w (q β) t-w α t) = _
      exact (smul_sub ..).symm
    have hF (t : ℝ) : extendDysonWindowPath hT (F β) t =
        κ • shortRangeGenerator (Rβ t) (w (q β) t-w α t) := by
      unfold F H
      rw [slope_def_module,hq]
      change shortRangeGenerator (Rβ t) (κ • (w (q β) t-w α t)) = _
      exact shortRangeGenerator_const_smul ..
    have hBase := (hSol (q β)).shortRangeMasked_shifted_primitive_difference hT J N (hSol α)
      (hW₀ _) (hW₀ _) (fun t => (hSep (q β) t).injective) (fun t => (hSep α t).injective)
    change ShortRangeForcedSolutionOn Rβ
      (fun t => shortRangeGenerator (Rβ t) (w (q β) t-w α t))
      (fun t => z (q β) t-z α t-(w (q β) t-w α t)) (Icc 0 T) at hBase
    have hMain : ShortRangeForcedSolutionOn Rβ (extendDysonWindowPath hT (F β))
        (extendDysonWindowPath hT (V β)) (Icc 0 T) := by
      rw [funext hV,funext hF]
      exact hBase.const_smul κ
    have h0 : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
    have hQβ : (q β).val = β := congrArg Subtype.val (projIcc_of_mem _ hβ.1)
    have hd : dysonInterpolateInitial β x y-dysonInterpolateInitial α.val x y = (β-α.val) • d := by
      funext i
      change (β*x i+(1-β)*y i)-(α.val*x i+(1-α.val)*y i) = (β-α.val)*(x i-y i)
      ring
    have hInit : extendDysonWindowPath hT (V β) 0 = extendDysonWindowPath hT Y 0 := by
      rw [hV 0,hY 0 h0,hv₀]
      unfold z w
      rw [extendDysonWindowPath_of_mem hT _ h0,extendDysonWindowPath_of_mem hT _ h0,
        extendDysonWindowPath_of_mem hT _ h0,extendDysonWindowPath_of_mem hT _ h0,hW₀,hW₀,
        sub_self,sub_zero,(hSol (q β)).initial,(hSol α).initial,hQβ,hd]
      exact inv_smul_smul₀ (sub_ne_zero.2 fun h => hβ.2 (mem_singleton_iff.2 h)) d
    exact ⟨hMain,hInit,fun t => shortRangeMaskedComparisonRate_symm hJ N _ _,
      fun t => shortRangeMaskedComparisonRate_nonneg J hN (hSep (q β) t).monotone (hSep α t).monotone⟩
  have hVT : Tendsto V L (𝓝 Y) := tendsto_shortRangeForcedWindow_of_inputs hT hAT hFT hYsol hEvent
  have hUT : Tendsto U L (𝓝 D) := by
    exact (hVT.add hHT).congr' (Eventually.of_forall fun β => sub_add_cancel (U β) (H β))
  refine ⟨D,hasDerivWithinAt_iff_tendsto_slope.2 hUT,?_,?_⟩
  · change Y ⟨0,left_mem_Icc.2 hT⟩+Φ ⟨0,left_mem_Icc.2 hT⟩ = d
    rw [hΦ₀,add_zero]
    exact hv₀
  · have hD' : D-Φ = Y := add_sub_cancel_right ..
    rw [hD']
    exact hYsol

end LevyProbe
