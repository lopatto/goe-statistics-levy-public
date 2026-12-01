module

public import Gaussian.MatrixBrownianRankBlocks
import TauCeti.MeasureTheory.Constructions.Pi

/-! Canonical mean-square rank endpoints and their independent interval laws. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace LevyProbe

section Endpoint

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
  (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n)

include hB hInd in
/-- The actual rank trace sum on a compact positive-time interval is square-integrable. -/
theorem memLp_matrixBrownianRankDyadicSum {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0) (k : ℕ) (i : Fin n) :
    MemLp (fun ω => matrixBrownianRankDyadicSum B ((symmetricFill x₀).map Complex.ofReal) s T k ω i) 2 P :=
  (exists_matrixBrownianRankDyadicL2Limit_hasLaw hB hInd x₀ hs T).choose k i

/-- `universalityperturbation2`: the canonical mean-square limit of the rank observations
on a positive-time interval, with the endpoint class independent of representative. -/
def matrixBrownianRankEndpointL2 {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0) (i : Fin n) : Lp ℝ 2 P :=
  (exists_matrixBrownianRankDyadicL2Limit_hasLaw hB hInd x₀ hs T).choose_spec.choose i

/-- The coordinate of the dyadic rank sum converges in `L²` to its canonical endpoint. -/
theorem tendsto_matrixBrownianRankDyadicSum_endpointL2 {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0) (i : Fin n) :
    Tendsto (fun k => (memLp_matrixBrownianRankDyadicSum hB hInd x₀ hs T k i).toLp
      (fun ω => matrixBrownianRankDyadicSum B ((symmetricFill x₀).map Complex.ofReal) s T k ω i))
      atTop (𝓝 (matrixBrownianRankEndpointL2 hB hInd x₀ hs T i)) :=
  (exists_matrixBrownianRankDyadicL2Limit_hasLaw hB hInd x₀ hs T).choose_spec.choose_spec.1 i

/-- The rank endpoints of a single positive-time interval jointly have the Gaussian product law. -/
theorem hasLaw_matrixBrownianRankEndpointL2 {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0) :
    HasLaw (fun ω i => matrixBrownianRankEndpointL2 hB hInd x₀ hs T i ω)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (2*T/(n:ℝ≥0))) P :=
  (exists_matrixBrownianRankDyadicL2Limit_hasLaw hB hInd x₀ hs T).choose_spec.choose_spec.2

/-- `universalityperturbation2`: rank endpoints on the adjacent intervals of any finite
positive-time partition jointly have the independent Gaussian interval and rank laws. -/
theorem hasLaw_matrixBrownianRankEndpointL2_blocks (t : ℕ → ℝ≥0) (ht : Monotone t)
    (ht₀ : 0 < t 0) (m : ℕ) :
    let hpos (a : Fin m) := ht₀.trans_le (ht (Nat.zero_le a.val))
    HasLaw (fun ω (a : Fin m) i =>
      matrixBrownianRankEndpointL2 hB hInd x₀ (hpos a) (t (a.val+1)-t a.val) i ω)
      (Measure.pi fun a : Fin m => Measure.pi fun _ : Fin n =>
        gaussianReal 0 (2 * (t (a.val+1) - t a.val) / (n : ℝ≥0))) P := by
  intro hpos
  let H₀ := (symmetricFill x₀).map Complex.ofReal
  let T (a : Fin m) := t (a.val+1) - t a.val
  let μ (a : Fin m) (_ : Fin n) := gaussianReal 0 (2 * T a / (n : ℝ≥0))
  let F (k : ℕ) (ω : Ω) (a : Fin m) (i : Fin n) := matrixBrownianRankDyadicSum B H₀ (t a.val) (T a) k ω i
  let Y (ai : Fin m × Fin n) := matrixBrownianRankEndpointL2 hB hInd x₀ (hpos ai.1) (T ai.1) ai.2
  let hCurry := TauCeti.measurePreserving_curry μ
  have hDF (k : ℕ) : HasLaw (F k) (Measure.pi fun a => Measure.pi (μ a)) P :=
    hasLaw_matrixBrownianRankDyadicBlockSums hB hInd H₀ t ht m k
  have hFlat (k : ℕ) : HasLaw (fun ω (ai : Fin m × Fin n) => F k ω ai.1 ai.2)
      (Measure.pi fun ai : Fin m × Fin n => μ ai.1 ai.2) P :=
    hCurry.symm.hasLaw.comp (hDF k)
  have hLim : HasLaw (fun ω ai => Y ai ω) (Measure.pi fun ai : Fin m × Fin n => μ ai.1 ai.2) P :=
    hasLaw_finite_real_pi_of_coordinate_L2
      (fun k ai => memLp_matrixBrownianRankDyadicSum hB hInd x₀ (hpos ai.1) (T ai.1) k ai.2)
      (fun ai => tendsto_matrixBrownianRankDyadicSum_endpointL2 hB hInd x₀ (hpos ai.1) (T ai.1) ai.2)
      (Eventually.of_forall hFlat)
  exact hCurry.hasLaw.comp hLim

end Endpoint

end LevyProbe
