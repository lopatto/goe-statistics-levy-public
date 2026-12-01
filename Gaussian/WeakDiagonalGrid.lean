module

public import Gaussian.WeakDiagonalBudgets
public import Gaussian.WeakDiagonalMesh
public import Gaussian.WeakDiagonalSeed
public import Local.BulkGridGeometry

/-! Simultaneous weak diagonal-start Gaussian estimates on the normalized spectral grid. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology

namespace LevyProbe

private theorem weakDiagonal_mesh_adjacent_le {n : ℕ} (hn : 0 < n)
    {lo H : ℝ} (hlo : (n : ℝ)⁻¹ ≤ lo) (hloH : lo ≤ H) (hH : H ≤ 1) {k : ℕ} (hk : k < n^5) :
    let v := bulkMeshHeight lo H (n^5) (k+1)
    let v' := bulkMeshHeight lo H (n^5) k
    2*|v-v'|/(v*v') ≤ 2*(n : ℝ)^(-3 : ℝ) := by
  intro v v'
  let N := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hlop : 0 < lo := (inv_pos.mpr hN).trans_le hlo
  have hM : 0 < n^5 := pow_pos hn _
  have hk' : k+1 ≤ n^5 := Nat.succ_le_of_lt hk
  have hv : N⁻¹ ≤ v := hlo.trans (bulkMeshHeight_mem_Icc hloH hM hk').1
  have hv' : N⁻¹ ≤ v' := hlo.trans (bulkMeshHeight_mem_Icc hloH hM hk.le).1
  have hD : |v-v'| = (H-lo)/(n^5 : ℕ) := by
    have he : v-v' = -((H-lo)/(n^5 : ℕ)) := by
      unfold v v'
      rw [bulkMeshHeight_succ]
      ring
    rw [he,abs_neg,abs_of_nonneg]
    exact div_nonneg (sub_nonneg.mpr hloH) (by positivity)
  have hStep :
      (H-lo)/(n^5 : ℕ) ≤ N^(-5 : ℝ) := by
    have h := bulk_mesh_step_le (L := 1) (by omega) hn
      (show H-lo ≤ (1 : ℕ) by push_cast; linarith only [hH,hlop])
    simpa only [one_mul] using h
  have hDen : (N⁻¹)^2 ≤ v*v' := by
    rw [pow_two]
    exact mul_le_mul hv hv' (inv_nonneg.mpr hN.le) ((inv_pos.mpr hN).trans_le hv).le
  calc
    _ ≤ 2*N^(-5 : ℝ)/(v*v') := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hD.trans_le hStep) (by norm_num))
      (mul_nonneg ((inv_pos.mpr hN).trans_le hv).le ((inv_pos.mpr hN).trans_le hv').le)
    _ ≤ 2*N^(-5 : ℝ)/(N⁻¹)^2 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos (inv_pos.mpr hN) _) hDen
    _ = 2*N^(-3 : ℝ) := by
      rw [inv_pow,div_inv_eq_mul,← Real.rpow_natCast N 2,mul_assoc,← Real.rpow_add hN]
      norm_num

/-- The finite weak Gaussian grid bound for any spectral rectangle where the
physical branch satisfies the scalar bounds. -/
theorem measureReal_gaussianFrom_weakDiagonal_on_grid_of_closedHeight {n : ℕ} (hn₀ : 0 < n)
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s lo hi floor H c A b L : ℝ} (hs : 0 < s) (hc : 0 < c) (hb : 0 < b) (hL : 1 ≤ L)
    (hLoHi : lo ≤ hi) (hFloor : 0 < floor) (hFloorH : floor ≤ H)
    (hfloorInv : (n : ℝ)⁻¹ ≤ floor) (hH₁ : H ≤ 1) (hTime : s ≤ H^2/2)
    (hStab : ∀ E η, E ∈ Icc lo hi → floor ≤ η → η ≤ H →
      let d := fun i => symmetricFill u i i
      let w := subordinatePoint u s E η
      c ≤ (freeStieltjes u s E η).im ∧ (freeStieltjes u s E η).im ≤ A ∧
      characteristicMass d s w ≤ 1 ∧ b ≤ (characteristicSlope d s w).re) :
    let ρ := min (c/4) (b*c/4)
    let C := 4*(1+1/c)+200000*Real.sqrt (A+ρ+2)/c+2/c
    let B₀ := (10+200000*Real.sqrt (3/H))*L^2*(H+H^2/2)/Real.sqrt ((n : ℝ)*H)
    B₀ ≤ H/4 → 8*B₀/H^2 ≤ ρ → 2*(n : ℝ)^(-3 : ℝ) ≤ ρ/2 →
    (∀ η, floor ≤ η → 1 ≤ (n : ℝ)*η ∧ C*L^2/Real.sqrt ((n : ℝ)*η) ≤ 1/4 ∧
      (8*A/b)*(C*L^2/Real.sqrt ((n : ℝ)*η)) ≤ ρ/2) →
    let M := n^5
    let d := fun i => symmetricFill u i i
    let E := fun a : Fin (M+1) => intervalGridPoint lo hi M a
    let η := fun k : Fin (M+1) => bulkMeshHeight floor H M k
    let ξ := fun k => C*L^2/Real.sqrt ((n : ℝ)*η k)
    (gaussianFrom u s).real {y | ∃ a k,
      let m₀ := freeStieltjes u s (E a) (η k)
      let m := traceResolvent y (E a) (η k)
      let w₀ := subordinatePoint u s (E a) (η k)
      (8*A/b)*ξ k < ‖m-m₀‖ ∨ ∃ i,
        (2*(8*A/(b*c)+1))*ξ k*(inversePole d w₀ i).im <
        ‖diagonalResolvent y i (E a) (η k)-inversePole d w₀ i‖} ≤
      ((M : ℝ)+1)^2*(n : ℝ)*4*Real.exp (-L^2) := by
  intro ρ C B₀ hSeedSmall hSeed hMesh hRate M d E η ξ
  have hH : 0 < H := hFloor.trans_le hFloorH
  have hM : 0 < M := pow_pos hn₀ _
  have hE (a : Fin (M+1)) : E a ∈ Icc lo hi :=
    intervalGridPoint_mem_Icc hLoHi hM a
  let v := fun k : ℕ => bulkMeshHeight floor H M k
  have hv (k : ℕ) (hk : k ≤ M) : v k ∈ Icc floor H :=
    bulkMeshHeight_mem_Icc hFloorH hM hk
  have hv₀ (k : ℕ) (hk : k ≤ M) : 0 < v k := hFloor.trans_le (hv k hk).1
  have hvN (k : ℕ) (hk : k ≤ M) : 1 ≤ (n : ℝ)*v k := (hRate _ (hv k hk).1).1
  have hAdjacent (k : ℕ) (hk : k < M) : 2*|v (k+1)-v k|/(v (k+1)*v k) ≤ ρ/2 :=
    (weakDiagonal_mesh_adjacent_le hn₀ hfloorInv hFloorH hH₁ hk).trans hMesh
  let J := Fin (M+1) × Fin (M+1)
  let S := {y | ∃ j : J, ∃ i,
    deformedDiagonalSchurThreshold y s i (E j.1) (η j.2) L <
      ‖deformedDiagonalSchurError u y s i (E j.1) (η j.2)‖}
  have hP := measureReal_deformedDiagonal_grid_schurFailure_le u hDiag hs hL
    (fun j : J => E j.1) (fun j : J => η j.2) (fun j => hv₀ j.2.val (Nat.le_of_lt_succ j.2.isLt))
  let _ : IsProbabilityMeasure (gaussianFrom u s) := by
    rw [← map_gaussianFromStandardUpper]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_gaussianFromStandardUpper u s).aemeasurable).2 inferInstance
  have hGood (y : UpperEntries n) (hy : y ∉ S) (a : Fin (M+1)) (k : ℕ) (hk : k ≤ M) (i : Fin n) :
      ‖deformedDiagonalSchurError u y s i (E a) (v k)‖ ≤
        deformedDiagonalSchurThreshold y s i (E a) (v k) L := by
    apply le_of_not_gt
    intro h
    exact hy ⟨(a,⟨k,Nat.lt_succ_of_le hk⟩),i,h⟩
  have hPoint (y : UpperEntries n) (hy : y ∉ S) (a k : Fin (M+1)) :
      let m₀ := freeStieltjes u s (E a) (η k)
      let m := traceResolvent y (E a) (η k)
      let w₀ := subordinatePoint u s (E a) (η k)
      ‖m-m₀‖ ≤ (8*A/b)*ξ k ∧ ∀ i,
        ‖diagonalResolvent y i (E a) (η k)-inversePole d w₀ i‖ ≤
          (2*(8*A/(b*c)+1))*ξ k*(inversePole d w₀ i).im := by
    have hB : (10+200000*Real.sqrt (3/H))*L^2*(H+s)/Real.sqrt ((n : ℝ)*H) ≤
        (10+200000*Real.sqrt (3/H))*L^2*(H+H^2/2)/Real.sqrt ((n : ℝ)*H) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl H) hTime) (by positivity)) (by positivity)
    have hvZ : v 0 = H := bulkMeshHeight_zero floor H M
    have hInit : ‖traceResolvent y (E a) (v 0)-freeStieltjes u s (E a) (v 0)‖ ≤ ρ := by
      rw [hvZ]
      have hSeedGood (i : Fin n) := hGood y hy a 0 (Nat.zero_le M) i
      have hSeedN := hvN 0 (Nat.zero_le M)
      rw [hvZ] at hSeedGood hSeedN
      have h := deformedDiagonal_seed_of_schur_good hn₀ u y hDiag hs.le hH hTime
        hSeedN hL (hB.trans hSeedSmall) hSeedGood
      exact h.trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)).trans hSeed)
    have hParams (j : ℕ) (hj : j ≤ M) :
        c ≤ (freeStieltjes u s (E a) (v j)).im ∧ (freeStieltjes u s (E a) (v j)).im ≤ A ∧
        characteristicMass d s (subordinatePoint u s (E a) (v j)) ≤ 1 ∧
        b ≤ (characteristicSlope d s (subordinatePoint u s (E a) (v j))).re ∧
        C*L^2/Real.sqrt ((n : ℝ)*v j) ≤ 1/4 ∧ (8*A/b)*(C*L^2/Real.sqrt ((n : ℝ)*v j)) ≤ ρ/2 := by
      obtain ⟨hLow,hUp,hMass,hSlope⟩ := hStab (E a) (v j)
        (hE a) (hv j hj).1 (hv j hj).2
      obtain ⟨_,hSmall,hRate'⟩ := hRate (v j) (hv j hj).1
      exact ⟨hLow,hUp,hMass,hSlope,hSmall,hRate'⟩
    exact deformedDiagonal_mesh_of_schur_good hn₀ u y hDiag v M hs hc hb hL hv₀ hvN
      hParams hAdjacent hInit (hGood y hy a) k.val (Nat.le_of_lt_succ k.isLt)
  refine (measureReal_mono (s₂ := S) ?_).trans ?_
  · rintro y ⟨a,k,hBad⟩
    by_contra hy
    obtain ⟨hTrace,hDiag'⟩ := hPoint y hy a k
    rcases hBad with hTrace' | ⟨i,hDiag''⟩
    · exact (not_lt_of_ge hTrace) hTrace'
    · exact (not_lt_of_ge (hDiag' i)) hDiag''
  · simpa only [S,J,pow_two,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one] using hP

/-- The weak grid estimate when the physical scalar bounds reach the real axis. -/
theorem measureReal_gaussianFrom_weakDiagonal_on_grid {n : ℕ} (hn₀ : 0 < n)
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s lo hi floor H c A b L : ℝ} (hs : 0 < s) (hc : 0 < c) (hb : 0 < b) (hL : 1 ≤ L)
    (hLoHi : lo ≤ hi) (hFloor : 0 < floor) (hFloorH : floor ≤ H)
    (hfloorInv : (n : ℝ)⁻¹ ≤ floor) (hH₁ : H ≤ 1) (hTime : s ≤ H^2/2)
    (hStab : ∀ E η, E ∈ Icc lo hi → 0 < η → η ≤ H →
      let d := fun i => symmetricFill u i i
      let w := subordinatePoint u s E η
      c ≤ (freeStieltjes u s E η).im ∧ (freeStieltjes u s E η).im ≤ A ∧
      characteristicMass d s w ≤ 1 ∧ b ≤ (characteristicSlope d s w).re) :
    let ρ := min (c/4) (b*c/4)
    let C := 4*(1+1/c)+200000*Real.sqrt (A+ρ+2)/c+2/c
    let B₀ := (10+200000*Real.sqrt (3/H))*L^2*(H+H^2/2)/Real.sqrt ((n : ℝ)*H)
    B₀ ≤ H/4 → 8*B₀/H^2 ≤ ρ → 2*(n : ℝ)^(-3 : ℝ) ≤ ρ/2 →
    (∀ η, floor ≤ η → 1 ≤ (n : ℝ)*η ∧ C*L^2/Real.sqrt ((n : ℝ)*η) ≤ 1/4 ∧
      (8*A/b)*(C*L^2/Real.sqrt ((n : ℝ)*η)) ≤ ρ/2) →
    let M := n^5
    let d := fun i => symmetricFill u i i
    let E := fun a : Fin (M+1) => intervalGridPoint lo hi M a
    let η := fun k : Fin (M+1) => bulkMeshHeight floor H M k
    let ξ := fun k => C*L^2/Real.sqrt ((n : ℝ)*η k)
    (gaussianFrom u s).real {y | ∃ a k,
      let m₀ := freeStieltjes u s (E a) (η k)
      let m := traceResolvent y (E a) (η k)
      let w₀ := subordinatePoint u s (E a) (η k)
      (8*A/b)*ξ k < ‖m-m₀‖ ∨ ∃ i,
        (2*(8*A/(b*c)+1))*ξ k*(inversePole d w₀ i).im <
        ‖diagonalResolvent y i (E a) (η k)-inversePole d w₀ i‖} ≤
      ((M : ℝ)+1)^2*(n : ℝ)*4*Real.exp (-L^2) :=
  measureReal_gaussianFrom_weakDiagonal_on_grid_of_closedHeight hn₀ u hDiag hs hc hb hL
    hLoHi hFloor hFloorH hfloorInv hH₁ hTime
    (fun E η hE hη hTop => hStab E η hE (hFloor.trans_le hη) hTop)

/-- The physical rectangle needed by the weak grid and the sharp Schur averaging. -/
structure StableGaussianTraceWindow {n : ℕ} (δ A : ℝ) (u : UpperEntries n) (E₀ r s : ℝ) : Prop where
  radius_pos : 0 < r
  radius_le_one : r ≤ 1
  time_pos : 0 < s
  time_le : s ≤ (1/(16*A^2))^2/2
  diagonal : ∀ i j, i ≠ j → symmetricFill u i j = 0
  stable : ∀ E η, E ∈ Icc (E₀-r/2) (E₀+r/2) → η ∈ Icc ((n : ℝ)^(4*δ-1)) (1/(16*A^2)) →
    let c := 1/A
    let b := min 1 (c/(A*(1+(4*A^2)^2)))
    let d := fun i => symmetricFill u i i
    let w := subordinatePoint u s E η
    c ≤ (freeStieltjes u s E η).im ∧ (freeStieltjes u s E η).im ≤ A ∧
    characteristicMass d s w ≤ 1 ∧ b ≤ (characteristicSlope d s w).re

/-- Original regularity implies the common stable-rectangle hypotheses. -/
theorem eventually_stableGaussianTraceWindow_of_regularAt {δ A : ℝ}
    (hδ : 0 < δ) (hA : 1 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt u E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) → StableGaussianTraceWindow δ A u E₀ r s := by
  obtain ⟨n₀,hChar⟩ := eventually_diagonalCharacteristic_regular_corridor hδ hA
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop (0 : ℕ)] with n hn₀ hn
  intro u E₀ r η₀ s hr hr₁ hη hScale hReg hs₀ hs₁ hDiag
  obtain ⟨hs,hTime,hStab⟩ := hChar n hn₀ hn u E₀ r η₀ s hr hr₁ hη hScale hReg hs₀ hs₁ hDiag
  refine ⟨hr,hr₁,hs,hTime,hDiag,fun E η hE hηMem => ?_⟩
  have hη₀ := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (4*δ-1)).trans_le hηMem.1
  exact hStab E η ⟨hE,hη₀,hη₀.le,hηMem.2⟩

/-- The uniform grid law only needs the physical characteristic stability on
its closed height corridor. In particular its time has no lower bound. -/
theorem eventually_gaussianFrom_weakDiagonal_on_stableGrid {δ A : ℝ}
    (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let H := 1/(16*A^2)
    let c := 1/A
    let b := min 1 (c/(A*(1+(4*A^2)^2)))
    let ρ := min (c/4) (b*c/4)
    let C := 4*(1+1/c)+200000*Real.sqrt (A+ρ+2)/c+2/c
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r s : ℝ),
      StableGaussianTraceWindow δ A u E₀ r s →
      let M := n^5
      let floor := (n : ℝ)^(4*δ-1)
      let L := Real.log n
      let d := fun i => symmetricFill u i i
      let E := fun a : Fin (M+1) => intervalGridPoint (E₀-r/2) (E₀+r/2) M a
      let η := fun k : Fin (M+1) => bulkMeshHeight floor H M k
      let ξ := fun k => C*L^2/Real.sqrt ((n : ℝ)*η k)
      (gaussianFrom u s).real {y | ∃ a k,
        let m₀ := freeStieltjes u s (E a) (η k)
        let m := traceResolvent y (E a) (η k)
        let w₀ := subordinatePoint u s (E a) (η k)
        (8*A/b)*ξ k < ‖m-m₀‖ ∨ ∃ i,
          (2*(8*A/(b*c)+1))*ξ k*(inversePole d w₀ i).im <
          ‖diagonalResolvent y i (E a) (η k)-inversePole d w₀ i‖} ≤
        ((M : ℝ)+1)^2*(n : ℝ)*4*Real.exp (-L^2) := by
  intro H c b ρ C
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hH : 0 < H := by unfold H; positivity
  have hH₁ : H ≤ 1 := by
    unfold H
    apply (div_le_one (by positivity)).2
    nlinarith only [hA,sq_nonneg (A-1)]
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := by unfold b; exact lt_min zero_lt_one (by positivity)
  have hρ : 0 < ρ := by unfold ρ; exact lt_min (by positivity) (by positivity)
  have hC : 0 ≤ C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_weakDiagonal_mesh_budgets hδ hδ₄ hH hρ hA₀ hb hC] with n hn hBudgets
  intro u E₀ r s hStart M floor L d E η ξ
  have hn₀ : 0 < n := Nat.succ_le_iff.mp hn
  have hN : 1 ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  obtain ⟨hFloor,hFloorH,hL,hSeedSmall,hSeed,hMesh,hRate⟩ := hBudgets
  have hfloorInv : (n : ℝ)⁻¹ ≤ floor := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hδ])
  exact measureReal_gaussianFrom_weakDiagonal_on_grid_of_closedHeight hn₀ u hStart.diagonal hStart.time_pos hc hb hL
    (by linarith only [hStart.radius_pos]) hFloor hFloorH hfloorInv hH₁ hStart.time_le
    (fun e h he hLo hHi => hStart.stable e h he ⟨hLo,hHi⟩) hSeedSmall hSeed hMesh hRate

/-- The weak diagonal-start part of `mestimategijestimate`, on the mesh used
for the final uniform estimate. The actual Gaussian probability is uniform
in the deterministic data, including the shrinking regularity window. -/
theorem eventually_gaussianFrom_weakDiagonal_on_grid {δ A : ℝ}
    (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let H := 1/(16*A^2)
    let c := 1/A
    let b := min 1 (c/(A*(1+(4*A^2)^2)))
    let ρ := min (c/4) (b*c/4)
    let C := 4*(1+1/c)+200000*Real.sqrt (A+ρ+2)/c+2/c
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt u E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      let M := n^5
      let floor := (n : ℝ)^(4*δ-1)
      let L := Real.log n
      let d := fun i => symmetricFill u i i
      let E := fun a : Fin (M+1) => intervalGridPoint (E₀-r/2) (E₀+r/2) M a
      let η := fun k : Fin (M+1) => bulkMeshHeight floor H M k
      let ξ := fun k => C*L^2/Real.sqrt ((n : ℝ)*η k)
      (gaussianFrom u s).real {y | ∃ a k,
        let m₀ := freeStieltjes u s (E a) (η k)
        let m := traceResolvent y (E a) (η k)
        let w₀ := subordinatePoint u s (E a) (η k)
        (8*A/b)*ξ k < ‖m-m₀‖ ∨ ∃ i,
          (2*(8*A/(b*c)+1))*ξ k*(inversePole d w₀ i).im <
          ‖diagonalResolvent y i (E a) (η k)-inversePole d w₀ i‖} ≤
        ((M : ℝ)+1)^2*(n : ℝ)*4*Real.exp (-L^2) := by
  intro H c b ρ C
  filter_upwards [eventually_stableGaussianTraceWindow_of_regularAt hδ hA,
    eventually_gaussianFrom_weakDiagonal_on_stableGrid hδ hδ₄ hA] with n hStart hWeak
  intro u E₀ r η₀ s hr hr₁ hη hScale hReg hs₀ hs₁ hDiag
  exact hWeak u E₀ r s (hStart u E₀ r η₀ s hr hr₁ hη hScale hReg hs₀ hs₁ hDiag)

end LevyProbe
