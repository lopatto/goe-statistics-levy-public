module

public import Reduction.Eigenvectors
import Mathlib.Topology.Maps.Proper.Basic

/-! Measurability of the eigenpair and resolvent events in Section 3. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `eigenvectors12`, `eigenvectors02`: for compact energy windows, the failure event
is Borel. At a fixed coordinate and weak threshold, the eigenvalue and unit vector
are witnesses in a compact space. Strict thresholds are recovered by a rational union. -/
theorem measurableSet_delocalizationFailure {n : ℕ} {K : Set ℝ} (hK : IsCompact K) (δ : ℝ) :
    MeasurableSet (@delocalizationFailure n K δ) := by
  classical
  let W := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let Q := {q : ℚ // Real.rpow (n : ℝ) (δ - 1 / 2) < (q : ℝ)}
  let S (i : Fin n) (q : Q) : Set (UpperEntries n × (K × W)) :=
    {v | (symmetricFill v.1).mulVec v.2.2.val.ofLp = v.2.1.val • v.2.2.val.ofLp ∧
      (q.val : ℝ) ≤ |v.2.2.val i|}
  have henergy : Continuous (fun v : UpperEntries n × (K × W) => v.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hcoord (i : Fin n) : Continuous (fun v : UpperEntries n × (K × W) => v.2.2.val i) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) i).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hmul :
      Continuous (fun v : UpperEntries n × (K × W) =>
        (symmetricFill v.1).mulVec v.2.2.val.ofLp) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct, symmetricFill]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply _).comp continuous_fst).mul (hcoord j)
  have hscalar :
      Continuous (fun v : UpperEntries n × (K × W) => v.2.1.val • v.2.2.val.ofLp) := by
    apply continuous_pi
    intro i
    exact henergy.mul (hcoord i)
  have hclosed (i : Fin n) (q : Q) : IsClosed (Prod.fst '' S i q) :=
    isClosedMap_fst_of_compactSpace _ <|
      (isClosed_eq hmul hscalar).inter (isClosed_le continuous_const (hcoord i).abs)
  have hevent : @delocalizationFailure n K δ = ⋃ i : Fin n, ⋃ q : Q, Prod.fst '' S i q := by
    ext x
    simp only [delocalizationFailure, mem_ofPred_eq, mem_iUnion, mem_image, S]
    constructor
    · rintro ⟨E, u, hE, heig, hunit, i, hi⟩
      obtain ⟨q, hq, hqi⟩ := exists_rat_btwn hi
      let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
      have hv : v ∈ W := by
        change dist v 0 = 1
        rw [dist_zero_right]
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        simpa only [EuclideanSpace.real_norm_sq_eq, one_pow] using hunit
      exact ⟨i, ⟨q, hq⟩, (x, ⟨E, hE⟩, ⟨v, hv⟩), ⟨heig, hqi.le⟩, rfl⟩
    · rintro ⟨i, q, ⟨_, E, v⟩, ⟨heig, hvi⟩, rfl⟩
      have hv : ‖v.val‖ = 1 := by
        have := v.property
        change dist v.val 0 = 1 at this
        rwa [dist_zero_right] at this
      have hunit : ∑ j, v.val.ofLp j ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hv, one_pow]
      exact ⟨E.val, v.val.ofLp, E.property, heig, hunit, i, q.property.trans_le hvi⟩
  rw [hevent]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun q => (hclosed i q).measurableSet

/-- `gijalpha1201`: arbitrary unions of strict resolvent exceedance events are open.
The continuous matrix data can depend on the witness, for example on an interpolation parameter. -/
theorem isOpen_resolventFailure {n : ℕ} {Ω T : Type*} [TopologicalSpace Ω]
    (matrix : T → Ω → UpperEntries n) (i j : T → Fin n) (E eta threshold : T → ℝ)
    (hmat : ∀ a, Continuous (matrix a)) (heta : ∀ a, eta a ≠ 0) :
    IsOpen {x | ∃ a : T, threshold a < ‖resolventEntry (matrix a x) (i a) (j a) (E a) (eta a)‖} := by
  have h (a : T) : IsOpen
      {x | threshold a < ‖resolventEntry (matrix a x) (i a) (j a) (E a) (eta a)‖} :=
    isOpen_lt continuous_const
      (((continuous_resolventEntry (i a) (j a) (E a) (eta a) (heta a)).comp (hmat a)).norm)
  convert isOpen_iUnion h using 1
  ext x
  simp only [mem_ofPred_eq, mem_iUnion]

end LevyProbe
