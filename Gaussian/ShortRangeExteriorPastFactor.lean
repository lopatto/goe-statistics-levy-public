module

public import Gaussian.ShortRangeExteriorForcePrefix

/-! Exact past factors for the original exterior interaction. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- If the full-path and scalar center-rate prefixes have measurable past factors,
then the actual exterior force prefix has their exact measurable composition. -/
theorem exists_shortRangeExteriorForce_prefix_pastFactor
    {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}
    {n : ℕ} {r T : ℝ} (hr : r ≤ T) (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n)) (N : ℝ)
    {Z : Ω → DysonWindowPath n T} {m : Ω → C(Icc (0:ℝ) T,ℝ)} {Past : Ω → H}
    (hZ : ∀ᵐ ω ∂P, ∀ t, Function.Injective (Z ω t))
    {Z₀ : H → DysonWindowPath n r} {m₀ : H → C(Icc (0:ℝ) r,ℝ)}
    (hZ₀ : Measurable Z₀) (hm₀ : Measurable m₀)
    (hPath : (fun ω => restrictDysonWindowPath hr (Z ω)) =ᵐ[P] Z₀ ∘ Past)
    (hRate : (fun ω => restrictDysonWindowScalarPath hr (m ω)) =ᵐ[P] m₀ ∘ Past) :
    ∃ F : H → DysonWindowPath n r, Measurable F ∧
      (fun ω => restrictDysonWindowPath hr (shortRangeExteriorForcePath J ext N (Z ω) (m ω))) =ᵐ[P]
        F ∘ Past := by
  let E := DysonWindowPath n r × C(Icc (0:ℝ) r,ℝ)
  let G : E → DysonWindowPath n r := fun p => shortRangeExteriorForcePath J ext N p.1 p.2
  let A : H → E := fun p => (Z₀ p,m₀ p)
  have hG : Measurable G := measurable_shortRangeExteriorForcePath J ext N
  have hA : Measurable A := hZ₀.prodMk hm₀
  refine ⟨G ∘ A,hG.comp hA,?_⟩
  filter_upwards [hZ,hPath,hRate] with ω h hP hM
  have hRaw := restrict_shortRangeExteriorForcePath hr J ext N h (m ω)
  change restrictDysonWindowPath hr (Z ω) = Z₀ (Past ω) at hP
  change restrictDysonWindowScalarPath hr (m ω) = m₀ (Past ω) at hM
  rw [hP,hM] at hRaw
  exact hRaw

end LevyProbe
