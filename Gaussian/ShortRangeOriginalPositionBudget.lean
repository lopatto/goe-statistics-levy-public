module

public import Gaussian.DysonRestartBrownianIncrements
public import Gaussian.ShortRangeRestartedCappedFamily

/-! The original capped paths have bounded positions on the event selected by a restart. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace LevyProbe

/-- The stopped energy bound for clipped restarted paths transfers back to the entire original
cap family on each event that fixes the coarse label cap and bounds the later force and start. -/
theorem ae_shortRange_original_positions_bounded_on_restart {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    {q T : ℝ≥0} (hqT : q ≤ T) (J : Fin (n+1) → Finset (Fin (n+1)))
    (hSym : ∀ i j, j ∈ J i ↔ i ∈ J j) (hNo : ∀ i, i ∉ J i)
    {N σ M L : ℝ} (hN : 0 < N) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k) (hγM : Antitone γ) (k₀ : ℕ)
    (z : Ω → Fin (n+1) → ℝ) (W : Ω → DysonWindowPath (n+1) T)
    (X : ℕ → Ω → DysonWindowPath (n+1) T) (d : Ω → ℝ → Fin (n+1) → ℝ)
    (hd : ∀ w, IntervalIntegrable (d w) volume 0 T) (hc : ∀ w, ContinuousOn (d w) (Icc (q:ℝ) T))
    (hX : ∀ k w, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeCappedRepulsion J N (γ k)) (z w)
      (W w+dysonWindowIntegrableSignalPrimitive (NNReal.coe_nonneg T) (hd w)) (X k w))
    (hWA : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (W w)))
    (hW : ∀ (r : ℝ≥0), r ≤ T → ∀ i, ∀ᵐ w ∂P,
      extendDysonWindowPath (NNReal.coe_nonneg T) (W w) r i = σ*B i r w)
    (hInit : Measurable[ℱ q] (fun w => X k₀ w ⟨q,NNReal.coe_nonneg q,by exact_mod_cast hqT⟩))
    (hFA : ∀ (r : ℝ≥0) (hr : (r:ℝ) ≤ (T:ℝ)-(q:ℝ)), Measurable[ℱ (q+r)] (fun w =>
      restrictDysonWindowPath hr (dysonWindowRestartForce (show (q:ℝ) ≤ T by exact_mod_cast hqT) (hc w)))) :
    let hT := NNReal.coe_nonneg T
    let τ (k : ℕ) (w : Ω) := dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (X k w)
    let x (k : ℕ) (w : Ω) := extendDysonWindowPath hT (X k w)
    (∀ w, Monotone (fun k => τ k w)) →
    (∀ {k l}, k ≤ l → ∀ w, EqOn (x k w) (x l w) (Icc 0 (τ k w))) →
    ∀ᵐ w ∂P, (q:ℝ) < τ k₀ w →
      (∀ i, |X k₀ w ⟨q,NNReal.coe_nonneg q,by exact_mod_cast hqT⟩ i| ≤ L) →
      (∀ t ∈ Icc (q:ℝ) T, ∀ i, |d w t i| ≤ M) →
      ∃ R > 0, ∀ k t, t ∈ Ico 0 (τ k w) → ∀ i, |x k w t i| ≤ R := by
  intro hT τ x hτ hCons
  let hq := NNReal.coe_nonneg q
  let hqT' : (q:ℝ) ≤ T := by exact_mod_cast hqT
  let U : ℝ≥0 := ⟨(T:ℝ)-(q:ℝ),sub_nonneg.mpr hqT'⟩
  let hShift : Monotone (fun t : ℝ≥0 => q+t) := monotone_id.const_add q
  let G := ℱ.comp hShift
  have hG (t : ℝ≥0) : G t = ℱ (q+t) := ℱ.comp_apply hShift t
  let B' (i : Fin (n+1)) (t : ℝ≥0) (w : Ω) := B i (q+t) w-B i q w
  let z₀ (w : Ω) := X k₀ w ⟨q,hq,hqT'⟩
  let z' (w : Ω) := dysonRestartClamp hL (z₀ w)
  let W' (w : Ω) : DysonWindowPath (n+1) U := translateDysonWindowPath hq hqT' (W w)
  let F (w : Ω) : DysonWindowPath (n+1) U := dysonWindowRestartForce hqT' (hc w)
  let F' (w : Ω) : DysonWindowPath (n+1) U := dysonWindowClippedForce hM (F w)
  have hzQ : Measurable[ℱ q] z' := (dysonRestartClamp hL).continuous.measurable.comp hInit
  have hz' : Measurable[G 0] z' := by rw [hG 0,add_zero]; exact hzQ
  have hzB (w : Ω) (i : Fin (n+1)) : |z' w i| ≤ L := abs_dysonRestartClamp_le hL (z₀ w) i
  have hF' (w : Ω) (s : Icc (0:ℝ) (U:ℝ)) (i : Fin (n+1)) : |F' w s i| ≤ M :=
    abs_dysonWindowClippedForce_le hM (F w) s i
  have hBA (i : Fin (n+1)) : IsFilteredPreBrownianReal G (B' i) P := (hB i).shift q
  have hWA' (r : ℝ≥0) (hr : r ≤ U) : Measurable[G r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ U by exact_mod_cast hr) (W' w)) := by
    rw [hG r]
    exact measurable_restartDysonWindowPath_prefix hqT W hWA r (NNReal.coe_le_coe.mpr hr)
  have hFA' (r : ℝ≥0) (hr : r ≤ U) : Measurable[G r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ U by exact_mod_cast hr) (F' w)) := by
    rw [hG r]
    exact measurable_clippedDysonWindowForce_prefix hM _ F (hFA r (NNReal.coe_le_coe.mpr hr))
  have hW' (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ U) (i : Fin (n+1)) : ∀ᵐ w ∂P,
      extendDysonWindowPath (NNReal.coe_nonneg U) (W' w) b i-
        extendDysonWindowPath (NNReal.coe_nonneg U) (W' w) a i = σ*(B' i b w-B' i a w) :=
    ae_extend_translateDysonWindowPath_sub_eq_brownian hqT hW a b hab (NNReal.coe_le_coe.mpr hb) i
  obtain ⟨Y,hY,hBY⟩ := exists_shortRange_adaptedCappedPositionFamily hBA U J hSym hNo hN hM γ hγ hγM
    z' W' F' hz' hWA' hFA' hW' hF' hzB
  filter_upwards [hBY] with w hw hq₀ hInitB hForceB
  obtain ⟨R,_,hBnd⟩ := hw
  have hJoin (k : ℕ) (hk : k₀ ≤ k) : translateDysonWindowPath hq hqT' (X k w) = Y k w := by
    have hEq := hCons hk w (show (q:ℝ) ∈ Icc 0 (τ k₀ w) from ⟨hq,hq₀.le⟩)
    change extendDysonWindowPath hT (X k₀ w) q = extendDysonWindowPath hT (X k w) q at hEq
    rw [extendDysonWindowPath_of_mem hT _ ⟨hq,hqT'⟩,extendDysonWindowPath_of_mem hT _ ⟨hq,hqT'⟩] at hEq
    exact translate_capped_solution_eq_of_restart_bounds hq hqT' J hN (hγ k) hM hL (hd w) (hc w)
      (hX k w) (hY k w) hEq.symm hInitB hForceB
  exact exists_shortRange_original_position_bound_of_restarts hq hqT' γ (fun k => X k w) (fun k => Y k w) k₀
    (hτ w) hq₀ (fun h => hCons h w) hJoin hBnd

end LevyProbe
