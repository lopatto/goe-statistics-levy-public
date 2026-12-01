module

public import Gaussian.AdditiveDriftWindowNested
public import Gaussian.AdditiveDriftWindowForcing
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Measurable removal of the cap on any path whose safe interval fills the horizon. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval NNReal

namespace LevyProbe

/-- A measurable observation gives both the first-hit time capped at the observation date and
the stopped path prefix. The observation uses only the available additive signal and force
prefixes. -/
theorem exists_measurable_additiveDriftWindowClosedObservation_forced_prefix
    {n : ℕ} {U : ℝ} (hU : 0 ≤ U) {R : (Fin n → ℝ) → Fin n → ℝ} {K L : ℝ≥0}
    (hR : LipschitzWith K R) (hL : ∀ x, ‖R x‖ ≤ L)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) :
    ∃ G : (Fin n → ℝ) × (DysonWindowPath n U × DysonWindowPath n U) → ℝ × DysonWindowPath n U,
      Measurable G ∧
      ∀ {T : ℝ} (hUT : U ≤ T) {z : Fin n → ℝ} {C B X : DysonWindowPath n T},
        AdditiveDriftWindowSolves (hU.trans hUT) R z
          (C+dysonWindowSignalPrimitive (hU.trans hUT) B) X →
        (min U (dysonWindowFirstHit (hU.trans hUT) A X),
          restrictDysonWindowPath hUT (dysonWindowClosedStopped (hU.trans hUT) hA X)) =
          G (z,restrictDysonWindowPath hUT C,restrictDysonWindowPath hUT B) := by
  obtain ⟨F,hF,hSol⟩ := exists_measurable_additiveDriftWindowSolution_forced_prefix hU hR hL
  let G (p : (Fin n → ℝ) × (DysonWindowPath n U × DysonWindowPath n U)) :=
    (dysonWindowFirstHit hU A (F p),dysonWindowClosedStopped hU hA (F p))
  have hG : Measurable G := ((measurable_dysonWindowFirstHit hU hA).comp hF).prodMk
    ((measurable_dysonWindowClosedStopped hU hA).comp hF)
  refine ⟨G,hG,?_⟩
  intro T hUT z C B X hX
  unfold G
  rw [← hSol hUT hX,dysonWindowFirstHit_restrict hU hUT hA X,
    dysonWindowClosedStopped_restrict hU hUT hA X]

/-- If one cap is safe until the end of the window, the nested family is eventually constant
there. Its measurable limit solves the uncapped integral equation. No regularity of the
uncapped drift is needed outside the safe configurations. -/
theorem exists_measurable_additiveDriftWindow_uncapped_of_nested {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (R : (Fin n → ℝ) → Fin n → ℝ) {Rcap : ℕ → (Fin n → ℝ) → Fin n → ℝ}
    {A : ℕ → Set (Fin n → ℝ)} (hA : ∀ k, IsClosed (A k))
    {F : ℕ → (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T}
    (hF : ∀ k, Measurable (F k))
    (hSol : ∀ k p, AdditiveDriftWindowSolves hT (Rcap k) p.1 p.2 (F k p))
    (hAgree : ∀ k x, x ∉ A k → Rcap k x = R x)
    (hSame : ∀ p {k l}, k ≤ l →
      EqOn (extendDysonWindowPath hT (F k p)) (extendDysonWindowPath hT (F l p))
        (Icc 0 (dysonWindowFirstHit hT (A k) (F k p)))) :
    ∃ X : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T, Measurable X ∧
      ∀ p k, dysonWindowFirstHit hT (A k) (F k p) = T →
        X p = F k p ∧ AdditiveDriftWindowSolves hT R p.1 p.2 (X p) := by
  let X (p : (Fin n → ℝ) × DysonWindowPath n T) := limUnder atTop (fun k => F k p)
  have hX : Measurable X := (StronglyMeasurable.limUnder (fun k => (hF k).stronglyMeasurable)).measurable
  refine ⟨X,hX,?_⟩
  intro p k hHit
  have hEq (l : ℕ) (hkl : k ≤ l) : F k p = F l p := by
    apply ContinuousMap.ext
    intro t
    have h := hSame p hkl
    rw [hHit] at h
    have he := h t.property
    rw [extendDysonWindowPath_of_mem hT _ t.property,extendDysonWindowPath_of_mem hT _ t.property] at he
    exact he
  have hEv : (fun l => F l p) =ᶠ[atTop] fun _ => F k p :=
    (eventually_ge_atTop k).mono fun l hl => (hEq l hl).symm
  have hLim : Tendsto (fun l => F l p) atTop (𝓝 (F k p)) :=
    tendsto_const_nhds.congr' hEv.symm
  have hx : X p = F k p := hLim.limUnder_eq
  refine ⟨hx,?_⟩
  rw [hx]
  intro t
  have hInt : (∫ v in (0:ℝ)..t.val, Rcap k (extendDysonWindowPath hT (F k p) v)) =
      ∫ v in (0:ℝ)..t.val, R (extendDysonWindowPath hT (F k p) v) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne T] with v hv hvt
    rw [uIoc_of_le t.property.1] at hvt
    have hLt := lt_of_le_of_ne (hvt.2.trans t.property.2) hv
    have hBefore : v < dysonWindowFirstHit hT (A k) (F k p) := hHit.symm ▸ hLt
    exact hAgree k _ (dysonWindowFirstHit_state_not_mem_before hT (hA k) (F k p) hvt.1.le hBefore)
  rw [← hInt]
  exact hSol k p t

end LevyProbe
