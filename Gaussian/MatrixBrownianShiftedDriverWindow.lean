module

public import Gaussian.MatrixBrownianRankDriverPast
public import Gaussian.MatrixBrownianRankZeroDriver
public import Gaussian.DysonSolutionPathSpace
public import Gaussian.ContinuousPathIndependence

/-! The compact-time spectral Brownian signal is independent of the pre-smoothing matrix history. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

section ShiftedSignal

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
  (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n) {s : ℝ≥0} (hs : 0 < s)
  {W : Fin n → ℝ≥0 → Ω → ℝ}

/-- The continuous positive-time spectral-rank driver has the joint increment law of the
standard Brownian vector, with every time block and rank independent. -/
theorem hasLaw_matrixBrownianRankContinuousDriver_standardIncrements
    (hMod : ∀ t i, (fun ω => Real.sqrt ((n:ℝ)/2) *
      matrixBrownianRankEndpointProcess hB hInd x₀ hs t ω i) =ᵐ[P] W i t)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) :
    HasLaw (fun ω (j : Fin m) i => W i (t (j.val+1)) ω - W i (t j.val) ω)
      (Measure.pi fun j : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 (t (j.val+1)-t j.val)) P := by
  let c := Real.sqrt ((n:ℝ)/2)
  let X := matrixBrownianRankEndpointProcess hB hInd x₀ hs
  have h := (hasLaw_standardizeDysonGaussianBlocks (n:=n) (fun j : Fin m => t (j.val+1)-t j.val)).comp
    (hasLaw_matrixBrownianRankEndpointProcess_increments hB hInd x₀ hs t ht m)
  apply h.congr
  have hAE : ∀ᵐ ω ∂P, ∀ (j : Fin m) (i : Fin n), c*X (t (j.val+1)) ω i = W i (t (j.val+1)) ω ∧
      c*X (t j.val) ω i = W i (t j.val) ω :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => (hMod (t (j.val+1)) i).and (hMod (t j.val) i)
  filter_upwards [hAE] with ω hω
  funext j i
  change W i (t (j.val+1)) ω-W i (t j.val) ω = c*(X (t (j.val+1)) ω i-X (t j.val) ω i)
  rw [mul_sub,(hω j i).1,(hω j i).2]

/-- `universalityperturbation2`: the full measurable rescaled spectral signal on a compact
window is independent of the original sample's full matrix history through the positive anchor.
This is independence of continuous paths, not only of one increment at a time. -/
theorem indepFun_matrixBrownianPast_dysonWindowSignal
    (hMod : ∀ t i, (fun ω => Real.sqrt ((n:ℝ)/2) *
      matrixBrownianRankEndpointProcess hB hInd x₀ hs t ω i) =ᵐ[P] W i t)
    (hW₀ : ∀ᵐ ω ∂P, ∀ i, W i 0 ω = 0)
    {a : ℝ} {T : ℝ≥0} {C : Ω → DysonWindowPath n (T:ℝ)} (hC : Measurable C)
    (hCW : ∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), C ω t = a • (fun i => W i t.val.toNNReal ω)) :
    IndepFun (fun ω (v : Iic s) => TauCeti.Probability.matrixBrownian 1 n
      ((symmetricFill x₀).map Complex.ofReal) B v ω) C P := by
  let H₀ := (symmetricFill x₀).map Complex.ofReal
  let past (ω : Ω) (v : Iic s) := TauCeti.Probability.matrixBrownian 1 n H₀ B v ω
  have hPast : AEMeasurable past P := measurable_fst.comp_aemeasurable
    (hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ s 0).aemeasurable
  let J := Icc (0:ℝ) (T:ℝ)
  let z₀ : J := ⟨0,le_rfl,NNReal.coe_nonneg _⟩
  have hC₀ : ∀ᵐ ω ∂P, C ω z₀ = 0 := by
    filter_upwards [hCW,hW₀] with ω hω h₀
    rw [hω z₀]
    funext i
    change a*W i (Real.toNNReal 0) ω = 0
    rw [Real.toNNReal_zero,h₀ i,mul_zero]
  refine indepFun_continuousPath_of_indep_increments hPast hC z₀ (fun t => t.property.1) hC₀ ?_
  intro t ht m
  let u (j : ℕ) := (t j).val.toNNReal
  have hu : Monotone u := fun _ _ hj => Real.toNNReal_mono (ht hj)
  have hI := indepFun_matrixBrownianPast_rankContinuousDriver_increments hB hInd x₀ hs hMod u hu m
  let restrict := matrixBrownianRestrictPast (n:=n) (s:=s) (t:=s+u 0) le_self_add
  have hR : Measurable restrict := measurable_matrixBrownianRestrictPast _
  let scale (z : Fin m → Fin n → ℝ) (j : Fin m) : Fin n → ℝ := a • z j
  have hScale : Measurable scale := Measurable.of_eval fun j => by
    have he : Measurable (fun z : Fin m → Fin n → ℝ => z j) := measurable_pi_apply j
    exact he.const_smul a
  refine (hI.comp hR hScale).congr .rfl ?_
  filter_upwards [hCW] with ω hω
  funext j
  rw [hω,hω]
  change a • ((fun i => W i (u (j.val+1)) ω) - (fun i => W i (u j.val) ω)) = _
  rw [smul_sub]

end ShiftedSignal

end LevyProbe
