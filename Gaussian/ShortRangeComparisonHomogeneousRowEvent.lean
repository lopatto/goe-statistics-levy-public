module

public import Gaussian.ShortRangeComparisonHomogeneousRows
import Mathlib.Tactic.Ring


/-! A common Borel event for the actual homogeneous comparison rows. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1050000

open Filter Set MeasureTheory
open scoped NNReal ENNReal Matrix

namespace LevyProbe

/-- The three Borel pieces used for the homogeneous row bounds can be
intersected on the given carrier and selected path. The common event
keeps the desired inverse-power probability. -/
theorem exists_eventually_shortRangeComparison_homogeneous_row_event
    {ω₁ ωℓ ωA ε₂ εb εcut εB η ρ floor cap rigidWide rigidFlat Dfar D : ℝ}
    (hω₁ : 0 < ω₁) (hℓ : ω₁+3*η < ωℓ) (hA : ωℓ+2*η < ωA) (hA₁ : ωA < 1)
    (hε₂ : 0 < ε₂) (hε₂₀ : ω₁-ε₂ ≥ 9*ω₁/10) (hη : 0 < η) (hη₀ : η ≤ 9*ω₁/10)
    (hB : 0 < εB) (hεb : 0 ≤ εb) (hCut : εb < εcut) (hCutℓ : ω₁+εcut < ωℓ)
    (hSrc : ω₁+εcut ≤ ωA-εB) (hThreshold : 3*η < εcut)
    (hFloor : 0 < floor) (hCap : 0 < cap) (hRigidWide : 0 ≤ rigidWide) :
    ∃ Kmid > 0, ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let ell := ⌊N^ωℓ⌋₊
      let centerCore := ⌊N^ωA⌋₊
      let observed := ⌊N^(ω₁+εb)⌋₊
      let near := ⌊N^(ω₁+εcut)⌋₊
      let sourceWidth := ⌊N^(ωA-εB)⌋₊
      let speed := ⌊N^(ωℓ+η)⌋₊
      let t₁ := N^(ω₁-1)
      let t₂ := N^(-ε₂)*t₁
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {T : ℝ≥0} (_hT : 2*t₁ ≤ (T:ℝ))
        (X : Ω → DysonWindowPath n T) (r force reference : ℝ → Ω → Fin n → ℝ)
        (left right center : Fin n) (_hCenter : center.val = (n-1)/2) (outerLeft outerRight : ℕ),
      left.val ≤ center.val-centerCore → center.val+centerCore ≤ right.val →
      outerLeft+ell ≤ left.val → right.val+ell ≤ outerRight → outerRight < n →
      ∀ (target : Matrix (Fin n) (Fin n) ℝ) (entry : ℝ) (geom long entries : Set Ω),
      let U (w : Ω) := shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val ell N⁻¹ (X w))
      let nearBlock := shortRangeIndexBlock center near
      let core := shortRangeIndexBlock center centerCore
      let q := ENNReal.ofReal (N^(-(D+1)))
      MeasurableSet geom → MeasurableSet long → MeasurableSet entries →
      P geomᶜ ≤ q → P longᶜ ≤ q → P entriesᶜ ≤ q →
      (∀ w ∈ geom, ShortRangeComparisonNativeGood (X w) (fun t => r t w) (fun t => force t w) (fun t => reference t w)
        left right center outerLeft outerRight ω₁ ωℓ ωA ε₂ η ρ floor cap rigidWide rigidFlat) →
      (∀ w ∈ long, ShortRangeDirectedTailOn 0 T ell center.val centerCore speed (N^(-(Dfar+1))) (U w)) →
      (∀ w ∈ entries, ∀ a : Fin n, Nat.dist a.val center.val ≤ sourceWidth → ∀ i : Fin n, Nat.dist i.val a.val ≤ ell/10 →
        ∀ t ∈ Icc (t₁-t₂) (t₁+t₂), |U w 0 t i a-target i a| ≤ entry) →
      ∃ event : Set Ω, MeasurableSet event ∧ event ⊆ geom ∩ long ∩ entries ∧
        P eventᶜ ≤ ENNReal.ofReal (N^(-D)) ∧
        ∀ w ∈ event, nearBlock ⊆ core ∧ nearBlock.card ≤ 3*near ∧
          ∀ i : Fin n, Nat.dist i.val center.val ≤ observed → ∀ t ∈ Icc (t₁-t₂) (t₁+t₂),
          (∀ a ∈ nearBlock, |U w 0 t i a-target i a| ≤ entry) ∧
          ((∑ j ∈ core\nearBlock, |U w 0 t i j|) ≤ Kmid*N^(-εcut)) ∧
          ∀ u ∈ Icc (0:ℝ) t, (∑ j ∈ Finset.univ\core, |U w u t i j|) ≤ N^(-Dfar) := by
  obtain ⟨Kmid,hKmid,hRows⟩ := exists_eventually_shortRangeComparison_homogeneous_rows
    hω₁ hℓ hA hA₁ hε₂ hε₂₀ hη hη₀ hB hεb hCut hCutℓ hSrc hThreshold hFloor hCap hRigidWide
    (ρ := ρ) (rigidFlat := rigidFlat) (Dfar := Dfar)
  refine ⟨Kmid,hKmid,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℕ),hRows] with n hn hRows
  intro N ell centerCore observed near sourceWidth speed t₁ t₂ Ω inst P T hT X r force reference left right center
    hCenter outerLeft outerRight hL hR hOL hOR hOut target entry geom long entries U nearBlock core q
    hGeomM hLongM hLocalM hGeomP hLongP hLocalP hGeom hLong hLocal
  have hN₃ : 3 ≤ N := by unfold N; exact_mod_cast hn
  have hN := zero_lt_three.trans_le hN₃
  let event := geom ∩ long ∩ entries
  refine ⟨event,(hGeomM.inter hLongM).inter hLocalM,le_rfl,?_,?_⟩
  · have hPow : N*N^(-(D+1)) = N^(-D) := by
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN,show (1:ℝ)+(-(D+1)) = -D by ring]
    calc
      P eventᶜ = P ((geomᶜ ∪ longᶜ)∪entriesᶜ) := by unfold event; rw [compl_inter,compl_inter]
      _ ≤ P (geomᶜ ∪ longᶜ)+P entriesᶜ := measure_union_le _ _
      _ ≤ P geomᶜ+P longᶜ+P entriesᶜ := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ q+q+q := add_le_add (add_le_add hGeomP hLongP) hLocalP
      _ = ENNReal.ofReal (3*N^(-(D+1))) := by
        unfold q
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hN.le _),
          ← ENNReal.ofReal_add (add_nonneg (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hN.le _))
            (Real.rpow_nonneg hN.le _)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hN₃ (Real.rpow_nonneg hN.le _)).trans_eq hPow)
  · intro w hw
    exact hRows hT (X w) (fun t => r t w) (fun t => force t w) (fun t => reference t w)
      left right center hCenter outerLeft outerRight hL hR hOL hOR hOut (hGeom w hw.1.1)
      (hLong w hw.1.2) target entry (hLocal w hw.2)

end LevyProbe
