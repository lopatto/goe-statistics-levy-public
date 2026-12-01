module

public import Gaussian.ShortRangeCappedPrefixEquation
public import Gaussian.ShortRangeFiniteCollisionLimit

/-! Every unsuccessful actual masked cap family with bounded positions has a finite collision. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- A compatible family of the original closed adjacent-gap capped solutions
can fail to reach the horizon only by producing a finite repeated value,
provided its positions stay bounded before the limiting exit. -/
theorem exists_shortRange_failedCaps_collision {n : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Fin (n+1) → Finset (Fin (n+1))) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    {N : ℝ} (hN : 0 < N) (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k) (hZero : Tendsto γ atTop (𝓝 0))
    (z : Fin (n+1) → ℝ) (hz : StrictMono z)
    (W : DysonWindowPath (n+1) T) (x : ℕ → DysonWindowPath (n+1) T)
    (hSol : ∀ k, AdditiveDriftWindowSolves hT.le (shortRangeCappedRepulsion J N (γ k)) z W (x k)) :
    let τ (k : ℕ) := dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (x k)
    let Y (k : ℕ) := extendDysonWindowPath hT.le (x k)
    let σ := sSup (range τ)
    Monotone τ → (∀ {k l : ℕ}, k ≤ l → EqOn (Y k) (Y l) (Icc 0 (τ k))) →
    (∀ k, τ k < T) →
    (∃ R, ∀ k t, t ∈ Ico 0 (τ k) → ∀ i, |Y k t i| ≤ R) →
    0 < σ ∧ σ ≤ T ∧ ∃ (X : ℝ → Fin (n+1) → ℝ) (L : Fin (n+1) → ℝ),
      ContinuousOn X (Ico 0 σ) ∧ (∀ k, EqOn X (Y k) (Ico 0 (τ k))) ∧
      (∀ t ∈ Ico 0 σ, StrictMono (X t)) ∧ Tendsto X (𝓝[<] σ) (𝓝 L) ∧
      Monotone L ∧ ∃ i : Fin n, L i.castSucc = L i.succ := by
  intro τ Y σ hMono hSame hNo hPos
  obtain ⟨hBd,hσ,hOrd,hEnds⟩ := shortRange_gapCaps_geometry_of_no_survivor hT γ hγ hZero
    x z hz (fun k => (hSol k).initial) hNo
  have hσT : σ ≤ T := csSup_le (range_nonempty τ) (by rintro _ ⟨k,rfl⟩; exact (hNo k).le)
  let D := extendDysonWindowPath hT.le W
  have hD : Continuous D := continuous_extendDysonWindowPath hT.le W
  obtain ⟨R,hR⟩ := hPos
  have hComp (i : Fin (n+1)) : ∃ M : ℝ, ∀ t ∈ Icc (0:ℝ) T, ‖D t i‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn ((continuous_apply i).comp hD).continuousOn
  choose M hM using hComp
  let M₀ := ∑ i, |M i|
  have hDB (k : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (τ k)) (i : Fin (n+1)) : |D t i| ≤ M₀ := by
    have hT' : t ∈ Icc (0:ℝ) T := ⟨ht.1,ht.2.le.trans (hNo k).le⟩
    have hb := hM i t hT'
    rw [Real.norm_eq_abs] at hb
    exact hb.trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  let C (i j : Fin (n+1)) := if j ∈ J i then (1:ℝ) else 0
  have hC (i j : Fin (n+1)) : 0 ≤ C i j := by dsimp [C]; split <;> norm_num
  have hCSym (i j : Fin (n+1)) : C j i = C i j := by simp only [C,hJ j i]
  refine ⟨hσ,hσT,exists_shortRange_finiteCollisionLimit hN C hC hCSym Y D hD τ γ hMono hBd hσ hZero
    (fun k => continuous_extendDysonWindowPath hT.le (x k))
    (fun hkl => (hSame hkl).mono Ico_subset_Icc_self) hOrd (R := R+M₀) ?_ ?_ hEnds⟩
  · intro k t ht i
    exact (abs_sub _ _).trans (add_le_add (hR k t ht i) (hDB k t ht i))
  · intro k a b ha hb hab i
    exact (hSol k).shortRange_prefix_exact J hN (hγ k) ha.1.le hab hb.2 i

end LevyProbe
