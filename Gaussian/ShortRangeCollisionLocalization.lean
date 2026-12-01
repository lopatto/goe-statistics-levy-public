module

public import Gaussian.DysonClusterFinalLocalization
public import Gaussian.DysonClusterCappedGuard
public import Gaussian.ShortRangeCountableRestarts

/-! Select all force, radius and gap localizations from a countable family. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal Topology

namespace LevyProbe

/-- A finite colliding ordered path with bounded positions enters a final cluster window
with integer norm and force bounds and reciprocal natural exterior and initial-radius cutoffs. -/
theorem exists_shortRange_countable_collision_localization {n : ℕ} {σ T : ℝ}
    (hσ : 0 < σ) (hσT : σ ≤ T) {Z : ℝ → Fin (n+1) → ℝ} {L : Fin (n+1) → ℝ}
    (hZ : Tendsto Z (𝓝[<] σ) (𝓝 L)) (hOrder : ∀ t ∈ Ico (0:ℝ) σ, StrictMono (Z t))
    (hCollide : ∃ i : Fin n, L i.castSucc = L i.succ)
    {B : ℝ} (hB : ∀ t ∈ Ico (0:ℝ) σ, ∀ i, |Z t i| ≤ B)
    {d : ℝ → Fin (n+1) → ℝ} (hD : ∀ q > 0, q ≤ T → ContinuousOn d (Icc q T))
    (U : Finset (Fin (n+1)) → ℕ → ℕ → ℝ) (hU : ∀ A M p, 0 < U A M p) :
    ∃ (A : Finset (Fin (n+1))) (i : Fin n) (M K p m : ℕ) (q : dysonRationalRestartTimes),
      i.castSucc ∈ A ∧ i.succ ∈ A ∧ 0 < (q.val:ℝ) ∧ (q.val:ℝ) < σ ∧
      (∀ i, |Z (q.val:ℝ) i| ≤ K) ∧
      (∀ t ∈ Icc (q.val:ℝ) T, ∀ i, |d t i| ≤ M) ∧
      1/((m:ℝ)+1) ≤ dysonClusterRadiusSq (fun i : A => Z (q.val:ℝ) i.val) ∧
      1/((m:ℝ)+1) ≤ U A M p ∧
      Tendsto (fun t => dysonClusterRadiusSq (fun i : A => Z t i.val)) (𝓝[<] σ) (𝓝 0) ∧
      ∀ t ∈ Ico (q.val:ℝ) σ, Z t ∈ dysonClusterCappedConfig A 0 (1/((p:ℝ)+1)) K (U A M p) := by
  obtain ⟨A,i,hi,hj,δ,hδ,hCut⟩ := exists_shortRange_finalCollisionCluster hσ hZ hOrder hCollide
  obtain ⟨p,hp⟩ := exists_nat_one_div_lt hδ
  obtain ⟨K,hK⟩ := exists_nat_ge B
  let b := σ/2
  have hb : 0 < b := half_pos hσ
  have hbs : b < σ := half_lt_self hσ
  have hbT := hbs.le.trans hσT
  obtain ⟨_,M,_,hM⟩ := exists_nat_shortRange_restart_caps hbT (fun _ : Fin (n+1) => 0) (hD b hb hbT)
  obtain ⟨v,hv,hv₀,hvs,hInitial,hCorridor,hZero⟩ := hCut hbs (hU A M p)
  let q : dysonRationalRestartTimes := ⟨(v:ℝ).toNNReal,⟨v,rfl⟩⟩
  have hq : (q.val:ℝ) = (v:ℝ) := Real.coe_toNNReal _ hv₀.le
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hInitial
  have hKU : 0 ≤ (K:ℝ) := by positivity
  refine ⟨A,i,M,K,p,m,q,hi,hj,?_,?_,?_,?_,?_,?_,hZero,?_⟩
  · rwa [hq]
  · rwa [hq]
  · intro j
    rw [hq]
    exact (hB _ ⟨hv₀.le,hvs⟩ j).trans hK
  · intro t ht j
    rw [hq] at ht
    exact hM t ⟨hv.le.trans ht.1,ht.2⟩ j
  · rw [hq]
    exact hm.le
  · exact hm.le.trans (hCorridor _ ⟨le_rfl,hvs⟩).1.le
  · intro t ht
    rw [hq] at ht
    have hStart : t ∈ Ico (0:ℝ) σ := ⟨hv₀.le.trans ht.1,ht.2⟩
    obtain ⟨hRad,hExt⟩ := hCorridor t ht
    refine ⟨fun j => ?_,fun j k => ?_,?_,hRad.le⟩
    · exact sub_nonneg.mpr ((hOrder t hStart).monotone (Fin.castSucc_le_succ j))
    · exact hp.le.trans (hExt j.val j.property k.val (Finset.mem_sdiff.mp k.property).2)
    · apply (pi_norm_le_iff_of_nonneg hKU).2
      intro j
      exact (by simpa only [Real.norm_eq_abs] using hB t hStart j : ‖Z t j‖ ≤ B).trans hK

end LevyProbe
