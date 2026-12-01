module

public import Gaussian.ShortRangeStoppedExpectationLimit
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Monotone

/-! Transferring a stopped energy expectation into a maximal bound on the safe event. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- A continuous path that crosses the level before the end of the interval has
energy at least that level at the infimum of its strict crossing times. -/
theorem le_shortRange_energy_firstCrossing {F : ℝ → ℝ} {a b q : ℝ}
    (hF : ContinuousOn F (Icc a b))
    (hCross : ∃ s ∈ Icc a b, q < F s) :
    q ≤ F (sInf ((Icc a b ∩ {s | q < F s}) ∪ {b})) := by
  obtain ⟨u, hu, hqu⟩ := hCross
  let J := (Icc a b ∩ {s | q < F s}) ∪ ({b} : Set ℝ)
  let S := F ⁻¹' Ici q ∩ Icc a b
  have hJ : BddBelow J := ⟨a, fun s hs => by
    rcases hs with hs | hs
    · exact hs.1.1
    · exact (mem_singleton_iff.mp hs).symm ▸ hu.1.trans hu.2⟩
  have huJ : u ∈ J := Or.inl ⟨hu, hqu⟩
  have hS : IsClosed S := by
    obtain ⟨V, hV, hEq⟩ := continuousOn_iff_isClosed.mp hF (Ici q) isClosed_Ici
    change IsClosed (F ⁻¹' Ici q ∩ Icc a b)
    rw [hEq]
    exact hV.inter isClosed_Icc
  have hJS : J ⊆ S ∪ {b} := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl ⟨hz.2.le,hz.1⟩
    · exact Or.inr hz
  have hMem : sInf J ∈ S ∪ {b} :=
    ((closure_minimal hJS (hS.union isClosed_singleton)) (csInf_mem_closure ⟨u,huJ⟩ hJ))
  rcases hMem with h | h
  · exact h.1
  · have hτb : sInf J = b := mem_singleton_iff.mp h
    have hub : u = b := hu.2.antisymm (hτb ▸ csInf_le hJ huJ)
    change q ≤ F (sInf J)
    rw [hτb, ← hub]
    exact hqu.le

/-- `universalityperturbation2`: stop at a strict breach of the safe conditions
or when the energy strictly crosses the level. On paths safe throughout the
interval, a crossing forces the stopped energy above the weak threshold. -/
theorem measure_shortRange_safeEnergy_crossing_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (G : ℝ → Set Ω) (F : ℝ → Ω → ℝ) {a b q C : ℝ}
    (hq : 0 < q) (hF₀ : ∀ s w, 0 ≤ F s w)
    (hCont : ∀ᵐ w ∂P, ContinuousOn (fun s => F s w) (Icc a b)) :
    let τ (w : Ω) := sInf ((Icc a b ∩ {s | w ∉ G s ∨ q < F s w}) ∪ {b})
    Integrable (fun w => F (τ w) w) P →
    (∫ w, F (τ w) w ∂P) ≤ C →
    P {w | (∀ s ∈ Icc a b, w ∈ G s) ∧ ∃ s ∈ Icc a b, q < F s w} ≤
      ENNReal.ofReal (C/q) := by
  intro τ hInt hE
  let A := {w | (∀ s ∈ Icc a b, w ∈ G s) ∧ ∃ s ∈ Icc a b, q < F s w}
  let Y (w : Ω) := F (τ w) w
  have hCover : ∀ᵐ w ∂P, w ∈ A → w ∈ {w | 1 ≤ q⁻¹ * Y w} := by
    filter_upwards [hCont] with w hc hw
    obtain ⟨hsafe, hcross⟩ := hw
    have hτ : τ w = sInf ((Icc a b ∩ {s | q < F s w}) ∪ {b}) := by
      unfold τ
      congr 1
      ext s
      simp only [mem_union,mem_inter_iff,mem_ofPred_eq]
      constructor
      · rintro (⟨hs, hbad | hF⟩ | hb)
        · exact (hbad (hsafe s hs)).elim
        · exact Or.inl ⟨hs,hF⟩
        · exact Or.inr hb
      · rintro (⟨hs,hF⟩ | hb)
        · exact Or.inl ⟨hs, Or.inr hF⟩
        · exact Or.inr hb
    have hLevel : q ≤ Y w := by
      change q ≤ F (τ w) w
      rw [hτ]
      exact le_shortRange_energy_firstCrossing hc hcross
    change 1 ≤ q⁻¹ * Y w
    simpa only [inv_mul_cancel₀ hq.ne'] using
      mul_le_mul_of_nonneg_left hLevel (inv_nonneg.mpr hq.le)
  calc
    P A ≤ P {w | 1 ≤ q⁻¹ * Y w} := measure_mono_ae hCover
    _ ≤ ENNReal.ofReal (∫ w, q⁻¹ * Y w ∂P) :=
      (hInt.const_mul q⁻¹).measure_le_integral
        (ae_of_all _ fun w => mul_nonneg (inv_nonneg.mpr hq.le) (hF₀ _ _)) (fun _ hw => hw)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_const_mul,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hq.le)

end LevyProbe
