module

public import Gaussian.PointwiseMeasurableCompactPath
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! A Borel ordered default for finite compact reference arrays. -/

@[expose] public section

noncomputable section

open MeasureTheory Set TopologicalSpace

namespace LevyProbe

/-- Compact reference paths on an inner band can be extended by endpoint
clamping. Membership in the closed set of ordered arrays gives a
pointwise Borel default, with no dependence on a sample-space event. -/
theorem exists_measurable_pointwise_clampedReferencePath
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {lo hi : Fin n} (h : lo ≤ hi)
    {T : ℝ} {q : Ω × Icc lo hi → C(Icc (0:ℝ) T,ℝ)} (hq : Measurable q) :
    ∃ Γ : Ω → Fin n → C(Icc (0:ℝ) T,ℝ), Measurable Γ ∧
      (∀ ω t, Monotone (fun i => Γ ω i t)) ∧
      ∀ ω (x : Icc (0:ℝ) T → Fin n → ℝ),
        (∀ t, MonotoneOn (x t) (Icc lo hi)) →
        (∀ (i : Icc lo hi) t, q (ω,i) t = x t i.val) →
        ∀ i t, Γ ω i t = x t (projIcc lo hi h i).val := by
  classical
  let I := Icc (0:ℝ) T
  let raw (ω : Ω) (i : Fin n) := q (ω,projIcc lo hi h i)
  have hRaw : Measurable raw := Measurable.of_eval fun _ =>
    hq.comp (measurable_id.prodMk measurable_const)
  let ordered : Set (Fin n → C(I,ℝ)) := {f | ∀ t : I, Monotone (fun i => f i t)}
  have hClosed : IsClosed ordered := by
    have he : ordered =
        ⋂ t : I, ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {f : Fin n → C(I,ℝ) | f i t ≤ f j t} := by
      ext f
      simp only [ordered,mem_ofPred_eq,mem_iInter,Monotone]
    rw [he]
    exact isClosed_iInter fun t => isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  let Γ (ω : Ω) := if raw ω ∈ ordered then raw ω else fun _ => ContinuousMap.const I 0
  have hΓ : Measurable Γ := Measurable.ite (hRaw hClosed.measurableSet) hRaw measurable_const
  refine ⟨Γ,hΓ,?_,?_⟩
  · intro ω t
    by_cases hGood : raw ω ∈ ordered
    · simpa only [Γ,ite_eq_left hGood] using hGood t
    · simp only [Γ,ite_eq_right hGood]
      exact monotone_const
  · intro ω x hx hEq i t
    have hRawEq (j : Fin n) (s : I) : raw ω j s = x s (projIcc lo hi h j).val :=
      hEq (projIcc lo hi h j) s
    have hGood : raw ω ∈ ordered := by
      intro s i j hij
      change raw ω i s ≤ raw ω j s
      rw [hRawEq,hRawEq]
      exact hx s (projIcc lo hi h i).property (projIcc lo hi h j).property (monotone_projIcc h hij)
    simpa only [Γ,ite_eq_left hGood] using hRawEq i t

end LevyProbe
