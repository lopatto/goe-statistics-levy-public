module

public import Gaussian.DysonClusterRationalRestart
public import Gaussian.ShortRangeFiniteCollisionLimit

/-! A genuine collision produces a finite cluster with a rational safe restart and separated exterior. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- A repeated adjacent pair in the finite limit picks out one equal-position
cluster. Its squared radius tends to zero while all its exterior gaps stay
positive. The final small-radius interval can start at a rational time. -/
theorem exists_shortRange_finalCollisionCluster {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {X : ℝ → Fin (n+1) → ℝ} {L : Fin (n+1) → ℝ}
    (hX : Tendsto X (𝓝[<] σ) (𝓝 L))
    (hOrder : ∀ t ∈ Ico 0 σ, StrictMono (X t))
    (hCollide : ∃ i : Fin n, L i.castSucc = L i.succ) :
    ∃ (A : Finset (Fin (n+1))) (i : Fin n), i.castSucc ∈ A ∧ i.succ ∈ A ∧
      ∃ δ > 0, ∀ {a b : ℝ}, a < σ → 0 < b →
        ∃ q : ℚ, a < (q:ℝ) ∧ 0 < (q:ℝ) ∧ (q:ℝ) < σ ∧
          0 < dysonClusterRadiusSq (fun j : A => X (q:ℝ) j.1) ∧
          (∀ t ∈ Ico (q:ℝ) σ, dysonClusterRadiusSq (fun j : A => X t j.1) < b ∧
            ∀ j ∈ A, ∀ k ∉ A, δ ≤ |X t j-X t k|) ∧
          Tendsto (fun t => dysonClusterRadiusSq (fun j : A => X t j.1)) (𝓝[<] σ) (𝓝 0) := by
  classical
  obtain ⟨i,hi⟩ := hCollide
  let c := L i.castSucc
  let A := Finset.univ.filter (fun j => L j = c)
  have hA (j : Fin (n+1)) : j ∈ A ↔ L j = c := by simp [A]
  have h₁ : i.castSucc ∈ A := (hA _).mpr rfl
  have h₂ : i.succ ∈ A := (hA _).mpr hi.symm
  let _ : Nonempty A := ⟨⟨i.castSucc,h₁⟩⟩
  let L' (x : Fin (n+1) → ℝ) (j : A) := x j.1
  have hL' : Continuous L' := continuous_pi (fun j => continuous_apply j.1)
  have hEg : L' L = fun _ : A => c := funext (fun j => (hA j.1).mp j.2)
  have hRad := (continuous_dysonClusterRadiusSq.continuousAt.tendsto.comp
    (hL'.continuousAt.tendsto.comp hX))
  have hZero : Tendsto (fun t => dysonClusterRadiusSq (fun j : A => X t j.1)) (𝓝[<] σ) (𝓝 0) := by
    rw [hEg,dysonClusterRadiusSq_const] at hRad
    exact hRad
  obtain ⟨δ,hδ,hSep⟩ := exists_eventually_collisionCluster_separation hX c
  refine ⟨A,i,h₁,h₂,δ,hδ,?_⟩
  intro a b ha hb
  have hSmall := (tendsto_order.mp hZero).2 b hb
  have hGap : ∀ᶠ t in 𝓝[<] σ, dysonClusterRadiusSq (fun j : A => X t j.1) < b ∧
      ∀ j ∈ A, ∀ k ∉ A, δ ≤ |X t j-X t k| := by
    filter_upwards [hSmall,hSep] with t h₀ hDispatch
    exact ⟨h₀,fun j hj k hk => (hDispatch j k ((hA j).mp hj) (fun h => hk ((hA k).mpr h))).le⟩
  obtain ⟨q,hq,hqσ,hWindow⟩ := exists_rat_Ico_of_eventually_nhdsLT (max_lt ha hσ) hGap
  have hq₀ : 0 < (q:ℝ) := (le_max_right a (0:ℝ)).trans_lt hq
  have hLt := hOrder (q:ℝ) ⟨hq₀.le,hqσ⟩ (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have hRad₀ : 0 < dysonClusterRadiusSq (fun j : A => X (q:ℝ) j.1) :=
    dysonClusterRadiusSq_pos_of_not_constant (i := ⟨i.castSucc,h₁⟩) (j := ⟨i.succ,h₂⟩) hLt.ne
  exact ⟨q,(le_max_left a (0:ℝ)).trans_lt hq,hq₀,hqσ,hRad₀,hWindow,hZero⟩

end LevyProbe
