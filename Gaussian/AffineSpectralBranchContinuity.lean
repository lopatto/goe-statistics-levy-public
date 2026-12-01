module

public import Gaussian.AffineSubordinationLimit

/-! Joint continuity of the positive-time physical branch on admissible carriers. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace LevyProbe

/-- The physical branch is jointly continuous in a label, time, and real energy on
any carrier where the scalar balance holds and the imaginary part has a positive
lower bound. -/
theorem continuous_affineSpectralBranch_of_fixed
    {X P : Type*} [MeasurableSpace X] [TopologicalSpace P]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {a t E : P → ℝ} {m : P → ℂ}
    (ha : Continuous a) (ht : Continuous t) (hE : Continuous E)
    (hT : ∀ p, 0 < t p) {c : ℝ} (hc : 0 < c) (hM : ∀ p, c ≤ (m p).im)
    (hFixed : ∀ p, m p = spectralMeasureStieltjes
      (μ.map (affineSpectralPosition base speed (a p))) ((E p:ℂ)+(t p:ℂ)*m p)) :
    Continuous m := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hAbove : ∀ᶠ q in 𝓝 p, 0 ≤ (E q:ℂ).im ∧ c ≤ (m q).im :=
    Eventually.of_forall fun q => ⟨by rw [Complex.ofReal_im],hM q⟩
  have hEq : ∀ᶠ q in 𝓝 p, spectralMeasureStieltjes
      (μ.map (affineSpectralPosition base speed (a q))) ((E q:ℂ)+(t q:ℂ)*m q) = m q :=
    Eventually.of_forall fun q => (hFixed q).symm
  exact tendsto_affineSubordination_of_positive_im μ hBase hSpeed (hT p) hc
    (by change 0 ≤ (E p:ℂ).im; simp) (ha.tendsto p) (ht.tendsto p)
    ((Complex.continuous_ofReal.comp hE).tendsto p) hAbove hEq
    (hc.trans_le (hM p)) (hFixed p).symm

end LevyProbe
