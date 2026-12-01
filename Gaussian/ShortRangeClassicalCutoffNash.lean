module

public import Gaussian.ShortRangeClassicalCutoffRates
public import Gaussian.ShortRangeNashKernel
public import Gaussian.ShortRangeIndexSobolev
import Mathlib.Tactic.Positivity

/-! The finite Nash estimate for the actual cutoff in a classically rigid bulk. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix

namespace LevyProbe

/-- A unit-mass nonnegative row or column with small entries on an
omitted set has small squared mass on that set. -/
theorem shortRangeSumSq_le_max_of_mass_le_one {ι : Type*} [Fintype ι]
    (S : Finset ι) (v : ι → ℝ) {cap : ℝ} (hCap : 0 ≤ cap)
    (hV : ∀ i, 0 ≤ v i) (hBound : ∀ i ∈ S, v i ≤ cap) (hMass : (∑ i, v i) ≤ 1) :
    (∑ i ∈ S, (v i)^2) ≤ cap := by
  calc
    _ ≤ ∑ i ∈ S, cap*v i := Finset.sum_le_sum fun i hi => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hBound i hi) (hV i)
    _ = cap*(∑ i ∈ S, v i) := by rw [Finset.mul_sum]
    _ ≤ cap*1 := mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hV i)).trans hMass) hCap
    _ = cap := mul_one _

/-- `universalityperturbation2`: the finite peak estimate for the actual
cutoff rates under classical rigidity and the two directions of
finite-speed leakage (LSY v4 (4.40)). The neighborhoods use only the
integer label radius, and no rigidity is needed outside their union. -/
theorem ShortRangeKernelOn.le_of_classical_cutoff_nash {n : ℕ} {a b : ℝ}
    {z reference : ℝ → Fin n → ℝ} {left right cutoff : ℕ} {scale mesh error : ℝ}
    {U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU : ShortRangeKernelOn (fun t => shortRangeIndexRate left right cutoff scale (z t)) a b U)
    (hCont : ∀ i, ContinuousOn (fun t => z t i) (Icc a b))
    (hOrder : ∀ t ∈ Icc a b, StrictMono (z t)) (hScale : 0 < scale) (hMesh : 0 < mesh)
    (hError : 0 ≤ error) (hCutoff : 0 < cutoff)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (hst : s < t) (i j : Fin n)
    (core rigid : Finset (Fin n)) (hCore : core ⊆ rigid)
    (hRoom : ∀ k ∈ core, cutoff ≤ k.val ∧ k.val+cutoff < n)
    (hNeighbors : ∀ k ∈ core, ∀ l : Fin n, Nat.dist k.val l.val ≤ cutoff → l ∈ rigid)
    (hRigid : ∀ u ∈ Icc s t, ∀ k ∈ rigid, |z u k-reference u k| ≤ error)
    (hSpacing : ∀ u ∈ Icc s t, ∀ k ∈ core, ∀ l ∈ rigid,
      |reference u k-reference u l| ≤ mesh*(Nat.dist k.val l.val : ℝ))
    {leakage : ℝ} (hLeak : 0 ≤ leakage)
    (hForward : ∀ u ∈ Icc s t, ∀ k ∉ core, U s u k j ≤ leakage)
    (hBackward : ∀ u ∈ Icc s t, ∀ k ∉ core, U u t i k ≤ leakage) :
    let C := (mesh+2*error)^2/scale
    U s t i j ≤ max (32/(cutoff:ℝ)) (max (Real.sqrt (8*leakage)) (80*C/(t-s))) := by
  let rate (u : ℝ) := shortRangeIndexRate left right cutoff scale (z u)
  let C := (mesh+2*error)^2/scale
  let neighbors (m : ℕ) (k : Fin n) := shortRangeIndexBlock k m
  have hC : 0 < C := by dsimp only [C]; positivity
  have hFull (u : ℝ) (hu : u ∈ Icc s t) : u ∈ Icc a b := Icc_subset_Icc hs.1 ht.2 hu
  have hSym (u : ℝ) (_ : u ∈ Icc a b) := shortRangeIndexRate_comm left right cutoff scale (z u)
  have hRate (u : ℝ) (_ : u ∈ Icc a b) := shortRangeIndexRate_nonneg left right cutoff hScale.le (z u)
  have hSize (m : ℕ) (_ : 1 ≤ m) (hm : m ≤ cutoff) (k : Fin n) (hk : k ∈ core) : m ≤ (neighbors m k).card := by
    unfold neighbors
    rw [card_shortRangeIndexBlock k m (hm.trans (hRoom k hk).1)
      ((Nat.add_le_add_left hm k.val).trans_lt (hRoom k hk).2)]
    omega
  have hEdge (u : ℝ) (hu : u ∈ Icc s t) (m : ℕ) (_ : 1 ≤ m) (hm : m ≤ cutoff) (k : Fin n)
      (hk : k ∈ core) (l : Fin n) (hl : l ∈ neighbors m k) (hne : k ≠ l) :
      1 ≤ C*(m:ℝ)^2*rate u k l := by
    have hd : Nat.dist k.val l.val ≤ m := (Finset.mem_filter.mp hl).2
    have hlr := hNeighbors k hk l (hd.trans hm)
    have hAdj : shortRangeIndexAdjacent left right cutoff k l := ⟨hne,Or.inl (hd.trans hm)⟩
    exact one_le_shortRangeIndexRate_mul_sq_of_classical_rigidity hAdj hd hScale hMesh hError (hOrder u (hFull u hu))
      (hRigid u hu k (hCore hk)) (hRigid u hu l hlr) (hSpacing u hu k hk l hlr)
  have hCol (u : ℝ) (hu : u ∈ Icc s t) : (∑ k ∈ Finset.univ \ core, (U s u k j)^2) ≤ leakage := by
    have hu' : u ∈ Icc s b := ⟨hu.1,hu.2.trans ht.2⟩
    exact shortRangeSumSq_le_max_of_mass_le_one _ (fun k => U s u k j) hLeak
      (fun k => hU.nonneg hSym hRate hs hu' k j)
      (fun k hk => hForward u hu k (Finset.mem_sdiff.mp hk).2) (hU.sum_column hSym hs hu' j).le
  have hRow (u : ℝ) (hu : u ∈ Icc s t) : (∑ k ∈ Finset.univ \ core, (U u t i k)^2) ≤ leakage := by
    have ht' : t ∈ Icc u b := ⟨hu.2,ht.2⟩
    exact shortRangeSumSq_le_max_of_mass_le_one _ (fun k => U u t i k) hLeak
      (fun k => hU.nonneg hSym hRate (hFull u hu) ht' i k)
      (fun k hk => hBackward u hu k (Finset.mem_sdiff.mp hk).2) (hU.sum_row hSym hRate (hFull u hu) ht' i).le
  exact hU.le_of_truncated_nash (continuousOn_shortRangeIndexRate z hCont hOrder left right cutoff scale)
    hSym hRate hs ht hst i j core neighbors hC hLeak hCutoff hSize hEdge hCol hRow

end LevyProbe
