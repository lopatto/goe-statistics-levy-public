module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Continuous compact paths can be read pointwise from Borel positive-time samples. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace LevyProbe

/-- A countable dense evaluation embedding selects the unique compact
continuous extension of the positive-time samples whenever it exists.
The selector is Borel on the whole observation space. -/
theorem exists_measurable_compactPath_of_positiveTime_values
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 < T)
    {f : Ω → ℝ → ℝ}
    (hMeas : ∀ t ∈ Ioc 0 T, Measurable (fun ω => f ω t)) :
    ∃ M : Ω → C(Icc (0:ℝ) T,ℝ), Measurable M ∧
      ∀ ω (g : C(Icc (0:ℝ) T,ℝ)), (∀ t : Icc (0:ℝ) T, 0 < t.val → g t = f ω t.val) →
        M ω = g := by
  classical
  let I := Icc (0:ℝ) T
  let t₀ : I := ⟨0,left_mem_Icc.mpr hT.le⟩
  let _ : Nonempty I := ⟨t₀⟩
  obtain ⟨times,hTimes⟩ := TopologicalSpace.exists_dense_seq I
  let code (g : C(I,ℝ)) (j : ℕ) := g (times j)
  have hCode : Continuous code := continuous_pi fun j => by
    change Continuous (fun g : C(I,ℝ) => g (times j))
    fun_prop
  have hInj : Function.Injective code := by
    intro g h hEq
    apply ContinuousMap.ext
    have hEq' : (g : I → ℝ) = h := hTimes.equalizer g.continuous h.continuous
      (funext fun j => congrFun hEq j)
    exact congrFun hEq'
  let encoder : MeasurableEmbedding code := hCode.measurableEmbedding hInj
  let q (k : ℕ) : ℝ := T*(1/((k:ℝ)+1))
  have hq (k : ℕ) : q k ∈ Ioc 0 T := by
    have hK : (1 : ℝ) ≤ (k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
    refine ⟨by unfold q; positivity,?_⟩
    exact mul_le_of_le_one_right hT.le ((div_le_one (by positivity)).mpr hK)
  have hqL : Tendsto q atTop (𝓝 0) := by
    simpa only [q,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T
  let valueZero (ω : Ω) := limUnder atTop (fun k => f ω (q k))
  have hZeroM : Measurable valueZero := (StronglyMeasurable.limUnder
    (fun k => (hMeas (q k) (hq k)).stronglyMeasurable)).measurable
  let evaluate (ω : Ω) (j : ℕ) := if 0 < (times j).val then f ω (times j).val else valueZero ω
  have hEvaluate : Measurable evaluate := by
    apply Measurable.of_eval
    intro j
    by_cases hj : 0 < (times j).val
    · simpa only [evaluate,ite_eq_left hj] using hMeas (times j).val ⟨hj,(times j).property.2⟩
    · simpa only [evaluate,ite_eq_right hj] using hZeroM
  refine ⟨encoder.invFun ∘ evaluate,encoder.measurable_invFun.comp hEvaluate,?_⟩
  intro ω g hAgree
  let qI (k : ℕ) : I := projIcc 0 T hT.le (q k)
  have hProj : Continuous (projIcc (0:ℝ) T hT.le) := continuous_projIcc
  have hqI : Tendsto qI atTop (𝓝 t₀) := by
    have h := (hProj.continuousAt (x := (0:ℝ))).tendsto.comp hqL
    rw [projIcc_of_mem _ t₀.property] at h
    exact h
  have hValue : valueZero ω = g t₀ := by
    apply Tendsto.limUnder_eq
    refine (g.continuous.continuousAt.tendsto.comp hqI).congr' (Eventually.of_forall fun k => ?_)
    change g (projIcc 0 T hT.le (q k)) = f ω (q k)
    rw [projIcc_of_mem _ (Ioc_subset_Icc_self (hq k))]
    exact hAgree _ (hq k).1
  have hCodeEq : evaluate ω = code g := by
    funext j
    by_cases hj : 0 < (times j).val
    · exact (ite_eq_left hj).trans (hAgree (times j) hj).symm
    · have ht : times j = t₀ := Subtype.ext (le_antisymm (le_of_not_gt hj) (times j).property.1)
      exact (ite_eq_right hj).trans (hValue.trans (congrArg g ht).symm)
  change encoder.invFun (evaluate ω) = g
  rw [hCodeEq]
  exact encoder.leftInverse_invFun g

end LevyProbe
