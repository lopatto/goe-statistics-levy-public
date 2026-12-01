module

public import Gaussian.ShortRangePositionCrossing
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.FieldSimp

/-! A uniform position exit bound survives nested gap caps and rules out position explosion. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

/-- On a continuous finite-dimensional path, every compact safe prefix is contained
in some integer position cap. -/
theorem measure_shortRange_positions_prefixCrossing_le_of_positionCaps
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {T R : ℝ}
    (x : ℝ → ι → Ω → ℝ) (G : ℝ → Set Ω) {C : ℝ≥0∞}
    (hC : ∀ᵐ w ∂P, ∀ i, Continuous (fun s => x s i w))
    (hCap : ∀ k : ℕ, P {w | ∃ u ∈ Icc (0:ℝ) T, (∃ i, R < |x u i w|) ∧
      ∀ s ∈ Icc (0:ℝ) u, w ∈ G s ∧ ∀ i, |x s i w| ≤ (k:ℝ)+1} ≤ C) :
    P {w | ∃ u ∈ Icc (0:ℝ) T, (∃ i, R < |x u i w|) ∧
      ∀ s ∈ Icc (0:ℝ) u, w ∈ G s} ≤ C := by
  let E (k : ℕ) : Set Ω := {w | ∃ u ∈ Icc (0:ℝ) T, (∃ i, R < |x u i w|) ∧
    ∀ s ∈ Icc (0:ℝ) u, w ∈ G s ∧ ∀ i, |x s i w| ≤ (k:ℝ)+1}
  have hMono : Monotone E := by
    intro k l hkl w hw
    obtain ⟨u,hu,hR,hG⟩ := hw
    have hkl' : (k:ℝ) ≤ l := by exact_mod_cast hkl
    exact ⟨u,hu,hR,fun s hs => ⟨(hG s hs).1,fun i =>
      ((hG s hs).2 i).trans (add_le_add_left hkl' 1)⟩⟩
  have hAE : {w | ∃ u ∈ Icc (0:ℝ) T, (∃ i, R < |x u i w|) ∧
      ∀ s ∈ Icc (0:ℝ) u, w ∈ G s} ≤ᵐ[P] (⋃ k, E k) := by
    classical
    filter_upwards [hC] with w hw h
    obtain ⟨u,hu,hR,hG⟩ := h
    have hBd (i : ι) : ∃ M : ℝ, ∀ s ∈ Icc (0:ℝ) u, ‖x s i w‖ ≤ M :=
      isCompact_Icc.exists_bound_of_continuousOn (hw i).continuousOn
    choose M hM using hBd
    obtain ⟨k,hk⟩ := exists_nat_ge (∑ i, |M i|)
    refine mem_iUnion.mpr ⟨k,u,hu,hR,fun s hs => ⟨hG s hs,?_⟩⟩
    intro i
    have hMi : M i ≤ ∑ j, |M j| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    have hx : |x s i w| ≤ M i := by simpa only [Real.norm_eq_abs] using hM i s hs
    exact hx.trans (hMi.trans (hk.trans (le_add_of_nonneg_right zero_le_one)))
  refine (measure_mono_ae hAE).trans ?_
  rw [hMono.measure_iUnion]
  exact iSup_le hCap

/-- For a consistent family of capped paths, the chance of crossing a fixed
position radius before any gap exit inherits the same bound as each cap. -/
theorem measure_shortRange_positions_before_nested_caps_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (x : ℕ → Ω → ℝ → ι → ℝ) (τ : ℕ → Ω → ℝ) {R : ℝ} {C : ℝ≥0∞}
    (hτ : ∀ w, Monotone (fun k => τ k w))
    (hAgree : ∀ {k l : ℕ}, k ≤ l → ∀ w t, t ∈ Ico 0 (τ k w) → x k w t = x l w t)
    (hEst : ∀ k, P {w | ∃ t ∈ Ico 0 (τ k w), ∃ i, R < |x k w t i|} ≤ C) :
    P {w | ∃ k, ∃ t ∈ Ico 0 (τ k w), ∃ i, R < |x k w t i|} ≤ C := by
  let E (k : ℕ) : Set Ω := {w | ∃ t ∈ Ico 0 (τ k w), ∃ i, R < |x k w t i|}
  have hMono : Monotone E := by
    intro k l hkl w hw
    obtain ⟨t,ht,i,hi⟩ := hw
    refine ⟨t, ⟨ht.1,ht.2.trans_le (hτ w hkl)⟩, i, ?_⟩
    rwa [← hAgree hkl w t ht]
  have he : {w | ∃ k, ∃ t ∈ Ico 0 (τ k w), ∃ i, R < |x k w t i|} = ⋃ k, E k := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion,E]
  rw [he,hMono.measure_iUnion]
  exact iSup_le hEst

/-- The cap-independent quadratic tail precludes explosion of positions before
the limiting gap-exit time. No measurability of the limiting lifetime is needed. -/
theorem ae_shortRange_positions_bounded_before_nested_caps {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (x : ℕ → Ω → ℝ → ι → ℝ) (τ : ℕ → Ω → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hτ : ∀ w, Monotone (fun k => τ k w))
    (hAgree : ∀ {k l : ℕ}, k ≤ l → ∀ w t, t ∈ Ico 0 (τ k w) → x k w t = x l w t)
    (hEst : ∀ R > 0, ∀ k, P {w | ∃ t ∈ Ico 0 (τ k w), ∃ i, R < |x k w t i|} ≤
      ENNReal.ofReal (C/(1+R^2))) :
    ∀ᵐ w ∂P, ∃ R > 0, ∀ k t, t ∈ Ico 0 (τ k w) → ∀ i, |x k w t i| ≤ R := by
  classical
  rw [ae_iff]
  let H : Set Ω := {w | ¬∃ R > 0, ∀ k t, t ∈ Ico 0 (τ k w) → ∀ i, |x k w t i| ≤ R}
  change P H = 0
  by_contra hH
  have hp : 0 < P.real H := ENNReal.toReal_pos hH (measure_ne_top P H)
  let ε := P.real H/2
  have hε : 0 < ε := half_pos hp
  let R := Real.sqrt (C/ε+1)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR₂ : R^2 = C/ε+1 := Real.sq_sqrt (by positivity)
  have hSmall : C/(1+R^2) ≤ ε := by
    rw [div_le_iff₀ (by positivity),hR₂]
    have hId : ε*(1+(C/ε+1)) = C+2*ε := by field_simp; ring
    rw [hId]
    linarith only [hε]
  have hSubset : H ⊆ {w | ∃ k, ∃ t ∈ Ico 0 (τ k w), ∃ i, R < |x k w t i|} := by
    intro w hw
    by_contra h
    exact hw ⟨R,hR,fun k t ht i => le_of_not_gt fun hi => h ⟨k,t,ht,i,hi⟩⟩
  have hab := (measure_mono hSubset).trans
    ((measure_shortRange_positions_before_nested_caps_le x τ hτ hAgree (hEst R hR)).trans
      (ENNReal.ofReal_le_ofReal hSmall))
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hab
  rw [ENNReal.toReal_ofReal hε.le] at hReal
  change P.real H ≤ P.real H/2 at hReal
  linarith only [hReal,hp]

end LevyProbe
