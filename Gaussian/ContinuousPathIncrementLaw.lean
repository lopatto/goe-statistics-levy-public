module

public import TauCeti.MeasureTheory.Measure.ContinuousMap
public import Mathlib.Probability.IdentDistrib
import TauCeti.Data.Finset.Sort

/-! Joint increment laws determine the law of continuous paths starting at zero. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace LevyProbe

/-- The law of a measurable continuous path with a fixed zero start is determined by the joint
laws of its successive increments over all deterministic finite partitions. -/
theorem identDistrib_continuousPath_of_increment_laws {T E Ω Ω' : Type*}
    [LinearOrder T] [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {F : Ω → C(T,E)} {G : Ω' → C(T,E)} (hF : Measurable F) (hG : Measurable G)
    (t₀ : T) (ht₀ : ∀ t, t₀ ≤ t)
    (hF₀ : ∀ᵐ ω ∂P, F ω t₀ = 0) (hG₀ : ∀ᵐ ω ∂Q, G ω t₀ = 0)
    (hLaw : ∀ (t : ℕ → T), Monotone t → ∀ m : ℕ,
      IdentDistrib (fun ω (j : Fin m) => F ω (t (j.val+1)) - F ω (t j.val))
        (fun ω (j : Fin m) => G ω (t (j.val+1)) - G ω (t j.val)) P Q) :
    IdentDistrib F G P Q := by
  classical
  refine ⟨hF.aemeasurable,hG.aemeasurable,?_⟩
  apply TauCeti.continuousMap_measure_ext_of_forall_finset_map_restrict_eq
  intro I
  let J := insert t₀ I
  have hJ : J.Nonempty := ⟨t₀, Finset.mem_insert_self _ _⟩
  obtain ⟨t,ht,_,_,hImage,htStart,_⟩ := J.exists_strictMonoOn_Iic_surj hJ
  let m := J.card-1
  have hStart : t 0 = t₀ := htStart.trans (le_antisymm
    (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) (ht₀ _))
  have he (a : I) : ∃ j ≤ m, t j = a.val := by
    have hm : a.val ∈ t '' Iic (J.card-1) := by
      rw [hImage]
      exact Finset.mem_insert_of_mem a.property
    exact hm
  let j (a : I) := (he a).choose
  have hj (a : I) : j a ≤ m ∧ t (j a) = a.val := (he a).choose_spec
  let A (z : Fin m → E) (a : I) := ∑ r ∈ Finset.range (j a), if hr : r < m then z ⟨r,hr⟩ else 0
  have hA : Measurable A := by
    apply Measurable.of_eval
    intro a
    refine Finset.measurable_sum _ fun r hr => ?_
    have h : r < m := (Finset.mem_range.1 hr).trans_le (hj a).1
    simpa only [dite_eq_left h] using
      (measurable_pi_apply (⟨r,h⟩ : Fin m) : Measurable (fun z : Fin m → E => z ⟨r,h⟩))
  have hTel (x : C(T,E)) (hx : x t₀ = 0) (a : I) :
      A (fun r : Fin m => x (t (r.val+1))-x (t r.val)) a = x a.val := by
    unfold A
    calc
      _ = ∑ r ∈ Finset.range (j a), (x (t (r+1))-x (t r)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [dite_eq_left ((Finset.mem_range.1 hr).trans_le (hj a).1)]
      _ = _ := by rw [Finset.sum_range_sub (fun r => x (t r)) (j a), (hj a).2, hStart, hx, sub_zero]
  let incF (ω : Ω) (r : Fin m) := F ω (t (r.val+1)) - F ω (t r.val)
  let incG (ω : Ω') (r : Fin m) := G ω (t (r.val+1)) - G ω (t r.val)
  let R (x : C(T,E)) := I.restrict (x : T→E)
  have hR : Measurable R := ContinuousMap.measurable_finsetRestrict I
  have hAEF : R ∘ F =ᵐ[P] A ∘ incF := by
    filter_upwards [hF₀] with ω hω
    exact funext fun a => (hTel (F ω) hω a).symm
  have hAEG : R ∘ G =ᵐ[Q] A ∘ incG := by
    filter_upwards [hG₀] with ω hω
    exact funext fun a => (hTel (G ω) hω a).symm
  change (P.map F).map R = (Q.map G).map R
  rw [Measure.map_map hR hF, Measure.map_map hR hG, Measure.map_congr hAEF, Measure.map_congr hAEG]
  exact ((hLaw t ht m).comp hA).map_eq

end LevyProbe
