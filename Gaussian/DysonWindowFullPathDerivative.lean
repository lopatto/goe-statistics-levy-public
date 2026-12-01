module

public import Gaussian.ShortRangeMaskedInterpolationDerivative

/-! The full Dyson interpolation derivative in the sup norm of the time path. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- The full common-signal interpolation is differentiable as a continuous time path.
This stronger path-norm conclusion feeds the exterior force of the shortened equation. -/
theorem exists_fullDysonWindowInterpolation_pathDerivative {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x y : Fin n → ℝ} {C : DysonWindowPath n T} {Z : Icc (0:ℝ) 1 → DysonWindowPath n T}
    (hZ : Continuous Z)
    (hG : ∀ α, ((dysonInterpolateInitial α.val x y,C),Z α) ∈ dysonWindowSolutionGraph n hT)
    (α : Icc (0:ℝ) 1) :
    ∃ D : DysonWindowPath n T,
      HasDerivWithinAt (fun β : ℝ => Z (projIcc 0 1 zero_le_one β)) D (Icc 0 1) α.val ∧
      D ⟨0,left_mem_Icc.2 hT⟩ = x-y ∧
      ShortRangeSolutionOn (fun t => dysonComparisonRate (extendDysonWindowPath hT (Z α) t)
        (extendDysonWindowPath hT (Z α) t)) (extendDysonWindowPath hT D) (Icc 0 T) := by
  let J (i : Fin n) := Finset.univ.erase i
  let zero : DysonWindowPath n T := 0
  let u₀ : Icc (0:ℝ) T := ⟨0,left_mem_Icc.2 hT⟩
  have hSym (i j : Fin n) : j ∈ J i ↔ i ∈ J j := by
    simp [J,ne_comm]
  have hZero : dysonWindowSignalPrimitive hT zero = 0 := by
    apply ContinuousMap.ext
    intro t
    change (∫ v in (0:ℝ)..t.val, (0:Fin n → ℝ)) = 0
    exact intervalIntegral.integral_zero
  have hSep (β : Icc (0:ℝ) 1) (t : Icc (0:ℝ) T) : StrictMono (Z β t) := by
    have h := (hG β).2.strictMono t.val t.property
    rw [extendDysonWindowPath_of_mem hT _ t.property] at h
    exact h
  have hSol (β : Icc (0:ℝ) 1) : AdditiveDriftWindowSolves hT
      (shortRangeMaskedDysonRepulsion J (n:ℝ)) (dysonInterpolateInitial β.val x y)
      (C+dysonWindowSignalPrimitive hT zero) (Z β) := by
    let z := extendDysonWindowPath hT (Z β)
    let W := extendDysonWindowPath hT C
    have hW : DysonPathOn T W z := (hG β).2
    have hStart : z 0 = dysonInterpolateInitial β.val x y := (hG β).1
    have hC₀ : C u₀ = 0 := by
      have h := hW.vector_integral_eq u₀.property
      change z 0 = z 0 + extendDysonWindowPath hT C 0 +
        ∫ v in (0:ℝ)..0, dysonRepulsion (z v) at h
      rw [intervalIntegral.integral_same,add_zero,extendDysonWindowPath_of_mem hT C u₀.property] at h
      exact add_left_cancel (by simpa only [add_zero] using h.symm)
    rw [hZero,add_zero]
    intro t
    have h := hW.vector_integral_eq t.property
    change extendDysonWindowPath hT (Z β) t.val = z 0 + extendDysonWindowPath hT C t.val +
      ∫ v in (0:ℝ)..t.val, dysonRepulsion (z v) at h
    rw [extendDysonWindowPath_of_mem hT _ t.property,extendDysonWindowPath_of_mem hT _ t.property,hStart] at h
    rw [hC₀,sub_zero]
    exact h
  have hF' : HasDerivWithinAt (fun β : ℝ => (fun _ : Icc (0:ℝ) 1 => zero) (projIcc 0 1 zero_le_one β))
      zero (Icc 0 1) α.val := hasDerivWithinAt_const α.val _ _
  obtain ⟨D,hD,h₀,hPath⟩ := exists_shortRangeMaskedInterpolation_derivative hT J hSym
    (Nat.cast_nonneg n) zero_le_one hZ hSol hSep α hF'
  refine ⟨D,hD,h₀,?_⟩
  intro t ht
  have h := hPath t ht
  have hRate (p : Fin n → ℝ) :
      shortRangeMaskedComparisonRate J (n:ℝ) p p = dysonComparisonRate p p := by
    funext i j
    by_cases e : i=j
    · subst j
      simp [shortRangeMaskedComparisonRate,dysonComparisonRate,J]
    · simp [shortRangeMaskedComparisonRate,dysonComparisonRate,J,Ne.symm e]
  change HasDerivWithinAt (extendDysonWindowPath hT D)
    (shortRangeGenerator (shortRangeMaskedComparisonRate J (n:ℝ)
      (extendDysonWindowPath hT (Z α) t) (extendDysonWindowPath hT (Z α) t))
      (extendDysonWindowPath hT D t) + 0) (Icc 0 T) t at h
  rw [hRate] at h
  simpa only [add_zero] using h

end LevyProbe
