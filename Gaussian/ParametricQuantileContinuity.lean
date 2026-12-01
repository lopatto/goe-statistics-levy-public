module

public import Gaussian.ParametricQuantileDerivative

/-! Continuity of an interior fixed cumulative rank in a moving law. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- A level curve inside an energy interval is continuous when the
cumulatives are strictly increasing and continuous in the parameter. -/
theorem continuousWithinAt_of_parametric_constant_level
    {F : ℝ → ℝ → ℝ} {E : ℝ → ℝ} {s : Set ℝ} {a lo hi : ℝ} (ha : a ∈ s)
    (hRange : ∀ b ∈ s, E b ∈ Ioo lo hi)
    (hStrict : ∀ b ∈ s, StrictMonoOn (F b) (Ioo lo hi))
    (hContinuous : ∀ x ∈ Ioo lo hi, ContinuousWithinAt (fun b => F b x) s a)
    (hFixed : ∀ b ∈ s, F b (E b) = F a (E a)) :
    ContinuousWithinAt E s a := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hA := hRange a ha
  let δ := min (ε/2) (min ((E a-lo)/2) ((hi-E a)/2))
  have hδ : 0 < δ := lt_min (half_pos hε)
    (lt_min (half_pos (sub_pos.mpr hA.1)) (half_pos (sub_pos.mpr hA.2)))
  have hδε : δ ≤ ε/2 := min_le_left _ _
  have hδL : δ ≤ (E a-lo)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδH : δ ≤ (hi-E a)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hL : E a-δ ∈ Ioo lo hi := ⟨by linarith only [hδL,hA.1],
    by linarith only [hδ,hA.2]⟩
  have hH : E a+δ ∈ Ioo lo hi := ⟨by linarith only [hδ,hA.1],
    by linarith only [hδH,hA.2]⟩
  have hLF : F a (E a-δ) < F a (E a) := hStrict a ha hL hA (by linarith only [hδ])
  have hHF : F a (E a) < F a (E a+δ) := hStrict a ha hA hH (by linarith only [hδ])
  have hLeft : ∀ᶠ b in 𝓝[s] a, F b (E a-δ) < F a (E a) :=
    (hContinuous _ hL).eventually (Iio_mem_nhds hLF)
  have hRight : ∀ᶠ b in 𝓝[s] a, F a (E a) < F b (E a+δ) :=
    (hContinuous _ hH).eventually (lt_mem_nhds hHF)
  filter_upwards [hLeft,hRight,self_mem_nhdsWithin (s := s) (a := a)] with b hbL hbH hb
  rw [← hFixed b hb] at hbL hbH
  have hBL := (hStrict b hb).lt_iff_lt hL (hRange b hb) |>.mp hbL
  have hBH := (hStrict b hb).lt_iff_lt (hRange b hb) hH |>.mp hbH
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hBL,hδε,hε],by linarith only [hBH,hδε,hε]⟩

end LevyProbe
