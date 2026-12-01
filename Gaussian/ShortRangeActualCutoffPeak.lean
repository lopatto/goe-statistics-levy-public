module

public import Gaussian.ShortRangeCutoffNashScale
public import Gaussian.ShortRangeCenteredTailGeometry
public import Gaussian.ShortRangeParticleKernelMap
public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The actual selected large-cutoff kernel peak from directed finite speed. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open Set
open scoped Matrix

namespace LevyProbe

/-- LSY (4.40) for the selected kernel of a collision-free shortened
path. Directed barriers supply both Nash leakages, and also cover
entries with one endpoint outside the broader bulk. -/
theorem shortRange_actual_cutoff_peak
    {n : ℕ} {a b : ℝ} (x : ShortRangeParticlePath n a b)
    (hx : x ∈ shortRangeDistinctParticlePaths n a b)
    (z reference : ℝ → Fin n → ℝ) (hZ : ∀ u : Icc a b, z u.val = x u)
    (hCont : ∀ i, ContinuousOn (fun u => z u i) (Icc a b))
    (hOrder : ∀ u ∈ Icc a b, StrictMono (z u))
    (left right large center focus inner nash core speed outerLeft outerRight : ℕ)
    (hLarge : 0 < large) (hFocus : focus+2*speed ≤ inner) (hInner : inner+2*speed ≤ nash)
    (hNash : nash ≤ core) (hOuter : outerRight < n)
    (hRoom : ∀ k : Fin n, Nat.dist k.val center ≤ nash →
      outerLeft+large ≤ k.val ∧ k.val+large ≤ outerRight)
    {mesh rigidity meshConstant rigidityConstant growth leakage : ℝ}
    (hMesh : 0 < mesh) (hRigid : 0 ≤ rigidity) (hMeshC : 0 ≤ meshConstant)
    (hRigidC : 0 ≤ rigidityConstant) (hGrowth : 1 ≤ growth) (hLeak : 0 ≤ leakage)
    (hMeshN : mesh ≤ meshConstant/(n:ℝ))
    (hRigidN : rigidity ≤ rigidityConstant*growth/(n:ℝ)) (hLeakN : 8*leakage ≤ ((n:ℝ)⁻¹)^2)
    (hReference : ∀ u ∈ Icc a b, ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight →
      |z u i-reference u i| ≤ rigidity)
    (hSpacing : ∀ u ∈ Icc a b, ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight →
      j.val ∈ Icc outerLeft outerRight → |reference u i-reference u j| ≤ mesh*(Nat.dist i.val j.val : ℝ))
    {s t : ℝ} (hst : (s,t) ∈ shortRangeTimeTriangle a b)
    (hTime : s < t) (hTime₁ : t-s ≤ 1) (hWidth : (n:ℝ)*(t-s) ≤ (large:ℝ)) :
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right large (n:ℝ)⁻¹ x)
    (∀ p ∈ shortRangeTimeTriangle s t, ∀ i j : Fin n,
      ((Nat.dist j.val center ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
        (Nat.dist i.val center ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
        (core < Nat.dist j.val center ∧ core < Nat.dist i.val center ∧
          ((j.val ≤ center ∧ center ≤ i.val) ∨ (i.val ≤ center ∧ center ≤ j.val)))) →
      U p.1 p.2 i j ≤ leakage) →
    ∀ i j : Fin n, Nat.dist i.val center ≤ focus ∨ Nat.dist j.val center ≤ focus →
      U s t i j ≤ (33+80*(meshConstant+2*rigidityConstant)^2)*growth^2/((n:ℝ)*(t-s)) := by
  intro U hTail i j hSmall
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hU : ShortRangeKernelOn (fun u => shortRangeIndexRate left right large (n:ℝ)⁻¹ (z u)) a b U :=
    shortRangeParticleKernel_spec left right large (n:ℝ)⁻¹ hx z hZ
  let S : Finset (Fin n) := Finset.univ.filter (fun k => Nat.dist k.val center ≤ nash)
  let rigid : Finset (Fin n) := Finset.univ.filter (fun k => k.val ∈ Icc outerLeft outerRight)
  have hS (k : Fin n) (hk : k ∈ S) := hRoom k (Finset.mem_filter.mp hk).2
  have hIN : inner ≤ core := (by omega : inner ≤ nash).trans hNash
  have hDistance (i j : Fin n) (hi : Nat.dist i.val center ≤ inner)
      (hj : nash < Nat.dist j.val center) : 2*speed < Nat.dist i.val j.val :=
    shortRange_centered_dist_lt_of_le_of_lt hInner hi hj
  have hForward (k j : Fin n) (hK : k ∉ S) (hJ : Nat.dist j.val center ≤ inner)
      (u : ℝ) (hu : u ∈ Icc s t) : U s u k j ≤ leakage := by
    have hK' : nash < Nat.dist k.val center := by
      simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and,not_le] using hK
    exact hTail (s,u) ⟨le_rfl,hu.1,hu.2⟩ k j
      (shortRange_centered_tail_case_of_one_inner (hDistance j k hJ hK') (Or.inr (hJ.trans hIN)))
  have hBackward (i k : Fin n) (hI : Nat.dist i.val center ≤ inner) (hK : k ∉ S)
      (u : ℝ) (hu : u ∈ Icc s t) : U u t i k ≤ leakage := by
    have hK' : nash < Nat.dist k.val center := by
      simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and,not_le] using hK
    exact hTail (u,t) ⟨hu.1,hu.2,le_rfl⟩ i k
      (shortRange_centered_tail_case_of_one_inner
        (by rw [Nat.dist_comm]; exact hDistance i k hI hK') (Or.inl (hI.trans hIN)))
  have hY : leakage ≤ Real.sqrt (8*leakage) := by
    have hN₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt : 1 ≤ n)
    have hInv : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN₁
    have hSq : ((n:ℝ)⁻¹)^2 ≤ 1 := by
      simpa using (sq_le_sq₀ (inv_nonneg.mpr hn.le) (zero_le_one : (0:ℝ) ≤ 1)).mpr hInv
    have h₈ : leakage ≤ 8 := by linarith only [hLeakN.trans hSq]
    calc
      leakage = Real.sqrt (leakage^2) := (Real.sqrt_sq hLeak).symm
      _ ≤ Real.sqrt (8*leakage) := by rw [pow_two]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h₈ hLeak)
  refine shortRange_cutoff_nash_peak_from_scale hn (sub_pos.mpr hTime) hTime₁ hWidth
    hMesh.le hRigid hMeshC hRigidC hGrowth hMeshN hRigidN hLeakN ?_
  by_cases hi : Nat.dist i.val center ≤ inner
  · by_cases hj : Nat.dist j.val center ≤ inner
    · have hSub : Icc s t ⊆ Icc a b := Icc_subset_Icc hst.1 hst.2.2
      refine hU.le_of_classical_cutoff_nash (reference := reference) hCont hOrder (inv_pos.mpr hn) hMesh hRigid hLarge
        ⟨hst.1,hst.2.1.trans hst.2.2⟩ hst.2 hTime i j S rigid ?_ ?_ ?_ ?_ ?_ hLeak
        (fun u hu k hk => hForward k j hk hj u hu) (fun u hu k hk => hBackward i k hi hk u hu)
      · intro k hk
        obtain ⟨hL,hR⟩ := hS k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by constructor <;> omega⟩
      · intro k hk
        obtain ⟨hL,hR⟩ := hS k hk
        constructor <;> omega
      · intro k hk l hl
        obtain ⟨hL,hR⟩ := hS k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        unfold Nat.dist at hl
        exact ⟨by omega,by omega⟩
      · exact fun u hu k hk => hReference u (hSub hu) k (Finset.mem_filter.mp hk).2
      · intro u hu k hk l hl
        obtain ⟨hL,hR⟩ := hS k hk
        exact hSpacing u (hSub hu) k l ⟨by omega,by omega⟩ (Finset.mem_filter.mp hl).2
    · have hF := hSmall.resolve_right (fun q => hj (q.trans (by omega)))
      have hd := shortRange_centered_dist_lt_of_le_of_lt hFocus hF (lt_of_not_ge hj)
      have hd' : 2*speed < Nat.dist j.val i.val := Nat.dist_comm i.val j.val ▸ hd
      have q := hTail (s,t) ⟨le_rfl,hst.2.1,le_rfl⟩ i j
        (shortRange_centered_tail_case_of_one_inner hd' (Or.inl (hi.trans hIN)))
      exact q.trans (hY.trans ((le_max_left _ _).trans (le_max_right _ _)))
  · have hF := hSmall.resolve_left (fun q => hi (q.trans (by omega)))
    have hd := shortRange_centered_dist_lt_of_le_of_lt hFocus hF (lt_of_not_ge hi)
    have q := hTail (s,t) ⟨le_rfl,hst.2.1,le_rfl⟩ i j
      (shortRange_centered_tail_case_of_one_inner hd (Or.inr (hF.trans (by omega))))
    exact q.trans (hY.trans ((le_max_left _ _).trans (le_max_right _ _)))

end LevyProbe
