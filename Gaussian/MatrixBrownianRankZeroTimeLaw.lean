module

public import Gaussian.MatrixBrownianRankZeroTime
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-! The independent Gaussian increment laws extend to the zero-time rank process. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace LevyProbe

section ZeroTimeLaw

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
  (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n)

/-- The rank process on the original probability space, anchored at time zero. -/
def matrixBrownianRankZeroProcess (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  matrixBrownianRankZeroEndpointL2 hB hInd x₀ i t ω

/-- `universalityperturbation2`: the actual time-zero rank process has stationary independent
Gaussian increments as a joint finite rank vector. Translating a grid forward by a positive
amount preserves its law. The `L²` continuity at zero then removes the translation. -/
theorem hasLaw_matrixBrownianRankZeroProcess_increments (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) :
    HasLaw (fun ω (j : Fin m) i => matrixBrownianRankZeroProcess hB hInd x₀ (t (j.val+1)) ω i -
      matrixBrownianRankZeroProcess hB hInd x₀ (t j.val) ω i)
      (Measure.pi fun j : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0
        (2*(t (j.val+1)-t j.val)/(n:ℝ≥0))) P := by
  let e (k : ℕ) : ℝ≥0 := 1/((k:ℝ≥0)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let u (k j : ℕ) : ℝ≥0 := e k + t j
  have hU (k : ℕ) : Monotone (u k) := fun _ _ hj => add_le_add le_rfl (ht hj)
  have hPos (k j : ℕ) : 0 < u k j := (show 0 < e k by unfold e; positivity).trans_le le_self_add
  have hShift (k j : ℕ) : u k (j+1) - u k j = t (j+1)-t j := add_tsub_add_eq_tsub_left ..
  let I := Fin m × Fin n
  let μ (a : Fin m) (_ : Fin n) := gaussianReal 0 (2*(t (a.val+1)-t a.val)/(n:ℝ≥0))
  let Z (i : Fin n) := matrixBrownianRankZeroEndpointL2 hB hInd x₀ i
  let F (k : ℕ) (ai : I) := Z ai.2 (u k (ai.1.val+1)) - Z ai.2 (u k ai.1.val)
  let Y (ai : I) := Z ai.2 (t (ai.1.val+1)) - Z ai.2 (t ai.1.val)
  let hCurry := TauCeti.measurePreserving_curry μ
  have hEach (k : ℕ) : HasLaw (fun ω (a : Fin m) i => F k (a,i) ω) (Measure.pi fun a => Measure.pi (μ a)) P := by
    have hL := hasLaw_matrixBrownianRankEndpointL2_blocks hB hInd x₀ (u k) (hU k) (hPos k 0) m
    simp only [hShift] at hL
    refine hL.congr (ae_of_all _ fun ω => funext fun a => funext fun i => ?_)
    have h := matrixBrownianRankZeroEndpointL2_sub hB hInd x₀ i (hPos k a.val) (hU k (Nat.le_succ a.val))
    exact congrArg (fun v : Lp ℝ 2 P => v ω) (h.trans (congrArg (fun w =>
      matrixBrownianRankEndpointL2 hB hInd x₀ (hPos k a.val) w i) (hShift k a.val)))
  have hFlat (k : ℕ) : HasLaw (fun ω ai => F k ai ω) (Measure.pi fun ai : I => μ ai.1 ai.2) P :=
    hCurry.symm.hasLaw.comp (hEach k)
  have hTv (j : ℕ) : Tendsto (fun k => u k j) atTop (𝓝 (t j)) := by
    simpa only [zero_add] using he.add_const (t j)
  have hZF (ai : I) : Tendsto (fun k => F k ai) atTop (𝓝 (Y ai)) :=
    ((continuous_matrixBrownianRankZeroEndpointL2 hB hInd x₀ ai.2).continuousAt.tendsto.comp
      (hTv (ai.1.val+1))).sub
      ((continuous_matrixBrownianRankZeroEndpointL2 hB hInd x₀ ai.2).continuousAt.tendsto.comp (hTv ai.1.val))
  have hMem (k : ℕ) (ai : I) : MemLp (F k ai : Ω→ℝ) 2 P := Lp.memLp _
  have hL : HasLaw (fun ω ai => Y ai ω) (Measure.pi fun ai : I => μ ai.1 ai.2) P :=
    hasLaw_finite_real_pi_of_coordinate_L2 hMem
      (fun ai => by simpa only [Lp.toLp_coeFn] using hZF ai) (Eventually.of_forall hFlat)
  refine (hCurry.hasLaw.comp hL).congr ?_
  have hAE : ∀ᵐ ω ∂P, ∀ (a : Fin m) (i : Fin n), Y (a,i) ω =
      Z i (t (a.val+1)) ω - Z i (t a.val) ω :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun i => Lp.coeFn_sub _ _
  exact hAE.mono fun ω hω => funext fun a => funext fun i => (hω a i).symm

end ZeroTimeLaw

end LevyProbe
