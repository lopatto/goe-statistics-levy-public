module

public import Gaussian.DysonWindowTranslatedExit
public import Gaussian.ShortRangeAdaptedCappedFamily

/-! A bounded restart after a surviving coarse cap bounds all earlier and finer cap prefixes. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- Two restart inputs agree whenever their initial coordinates and continuous forcing
are already within the clipping bounds. -/
theorem translate_capped_solution_eq_of_restart_bounds {n : ℕ} {q T : ℝ}
    (hq : 0 ≤ q) (hqT : q ≤ T) (J : Fin (n+1) → Finset (Fin (n+1)))
    {N γ M L : ℝ} (hN : 0 < N) (hγ : 0 < γ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    {d : ℝ → Fin (n+1) → ℝ} (hd : IntervalIntegrable d volume 0 T) (hc : ContinuousOn d (Icc q T))
    {z z₀ : Fin (n+1) → ℝ} {W X : DysonWindowPath (n+1) T} {Y : DysonWindowPath (n+1) (T-q)}
    (hX : AdditiveDriftWindowSolves (hq.trans hqT) (shortRangeCappedRepulsion J N γ) z
      (W+dysonWindowIntegrableSignalPrimitive (hq.trans hqT) hd) X)
    (hY : AdditiveDriftWindowSolves (sub_nonneg.mpr hqT) (shortRangeCappedRepulsion J N γ)
      (dysonRestartClamp hL z₀) (dysonWindowForcedSignal (sub_nonneg.mpr hqT)
        (translateDysonWindowPath hq hqT W) (dysonWindowClippedForce hM (dysonWindowRestartForce hqT hc))) Y)
    (hInitEq : X ⟨q,hq,hqT⟩ = z₀) (hInit : ∀ i, |z₀ i| ≤ L)
    (hForce : ∀ t ∈ Icc q T, ∀ i, |d t i| ≤ M) :
    translateDysonWindowPath hq hqT X = Y := by
  let F := dysonWindowRestartForce hqT hc
  have hC : dysonWindowClippedForce hM F = F := by
    apply ContinuousMap.ext
    intro t
    change dysonRestartClamp hM (d (t.val+q)) = d (t.val+q)
    exact dysonRestartClamp_eq hM
      (hForce _ ⟨le_add_of_nonneg_left t.property.1,le_sub_iff_add_le.mp t.property.2⟩)
  have hLip := lipschitzWith_shortRangeCappedRepulsion J hN hγ
  have hRest := hX.translate_integrable_forced hq hqT hLip.continuous hd hc
  rw [hInitEq] at hRest
  change AdditiveDriftWindowSolves _ _ _ (dysonWindowForcedSignal _ _ (dysonWindowClippedForce hM F)) _ at hY
  rw [dysonRestartClamp_eq hL hInit,hC] at hY
  exact hRest.eq_of_same_input hLip hY

/-- If each fine restart has bounded positions up to its gap exit, then the original family
has a uniform bound from zero to every gap exit. -/
theorem exists_shortRange_original_position_bound_of_restarts {n : ℕ} {q T : ℝ} (hq : 0 ≤ q) (hqT : q ≤ T)
    (γ : ℕ → ℝ) (X : ℕ → DysonWindowPath (n+1) T) (Y : ℕ → DysonWindowPath (n+1) (T-q))
    (k₀ : ℕ) {R : ℝ} :
    let hT := hq.trans hqT
    let hU := sub_nonneg.mpr hqT
    let τ (k : ℕ) := dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (X k)
    let τ' (k : ℕ) := dysonWindowFirstHit hU (dysonAdjacentGapBadSet n (γ k)) (Y k)
    Monotone τ → q < τ k₀ →
    (∀ {k l}, k ≤ l → EqOn (extendDysonWindowPath hT (X k)) (extendDysonWindowPath hT (X l)) (Icc 0 (τ k))) →
    (∀ k ≥ k₀, translateDysonWindowPath hq hqT (X k) = Y k) →
    (∀ k t, t ∈ Ico 0 (τ' k) → ∀ i, |extendDysonWindowPath hU (Y k) t i| ≤ R) →
    ∃ C > 0, ∀ k t, t ∈ Ico 0 (τ k) → ∀ i, |extendDysonWindowPath hT (X k) t i| ≤ C := by
  intro hT hU τ τ' hτ hq₀ hCons hRestart hBound
  let C := max R ‖X k₀‖ + 1
  have hC : 0 < C := by unfold C; linarith only [le_max_right R ‖X k₀‖,norm_nonneg (X k₀)]
  refine ⟨C,hC,?_⟩
  intro k t ht i
  have hCoarse : |extendDysonWindowPath hT (X k₀) t i| ≤ C := by
    change |X k₀ (projIcc 0 T hT t) i| ≤ C
    have h := (norm_le_pi_norm (X k₀ (projIcc 0 T hT t)) i).trans ((X k₀).norm_coe_le_norm _)
    have hc : ‖X k₀‖ ≤ C := by unfold C; linarith only [le_max_right R ‖X k₀‖]
    simpa only [Real.norm_eq_abs] using h.trans hc
  by_cases hk : k ≤ k₀
  · rw [hCons hk ⟨ht.1,ht.2.le⟩]
    exact hCoarse
  have hk' : k₀ ≤ k := (lt_of_not_ge hk).le
  by_cases htq : t ≤ q
  · rw [← hCons hk' ⟨ht.1,htq.trans hq₀.le⟩]
    exact hCoarse
  have ht' : q ≤ t := (lt_of_not_ge htq).le
  have htT := ht.2.le.trans ((dysonWindowFirstHit_mem_Icc hT (isClosed_dysonAdjacentGapBadSet n _) (X k)).2)
  have hShift : τ' k = τ k-q := by
    change dysonWindowFirstHit hU (dysonAdjacentGapBadSet n (γ k)) (Y k) = _
    rw [← hRestart k hk']
    exact dysonWindowFirstHit_translate hq hqT (isClosed_dysonAdjacentGapBadSet n _) (X k)
      (hq₀.le.trans (hτ hk'))
  have hu : t-q ∈ Ico 0 (τ' k) := by rw [hShift]; exact ⟨sub_nonneg.mpr ht',sub_lt_sub_right ht.2 q⟩
  have he := extend_translateDysonWindowPath_of_mem hq hqT (X k)
    (show t-q ∈ Icc 0 (T-q) from ⟨hu.1,sub_le_sub_right htT q⟩)
  rw [hRestart k hk',sub_add_cancel] at he
  rw [← he]
  exact (hBound k (t-q) hu i).trans (by unfold C; linarith only [le_max_left R ‖X k₀‖])

end LevyProbe
