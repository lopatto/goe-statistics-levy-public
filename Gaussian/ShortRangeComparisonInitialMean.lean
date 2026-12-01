module

public import Gaussian.ShortRangeComparisonInitialSmoothing
public import Gaussian.ShortRangeInitialEnergyAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Averaging the initial comparison error over the auxiliary start. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators NNReal Matrix

namespace LevyProbe

/-- Along a collision-free compact sample path the initial comparison
error is continuous when its start time and evaluation time move together. -/
theorem continuousOn_shortRangeKernelCauchyComparisonPaths_initial_energy
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right radius : ℕ)
    {scale amplitude : ℝ} (hScale : 0 ≤ scale) (source : Fin n) (origin mesh : ℝ)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ : ℝ} (h₀ : 0 < s₀) (hWindow : start ≤ last) (ω : Ω)
    (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n start last)
    (hPosition : ∀ t : Icc start last, position t.val ω = path ω t) :
    let p (s : ℝ) := shortRangeKernelCauchyComparisonPaths path position r left right radius scale amplitude source
      origin mesh density cutoff s₀ s
    ContinuousOn (fun s => ∑ i, ((p s).diff s ω i)^2) (Icc start last) := by
  intro p
  let w := shortRangeComparisonKernelWeight path left right radius scale amplitude source
  let τ := Real.toNNReal s₀
  let f := truncatedCauchyLebesgueDensity τ density cutoff
  have hSmooth : Continuous f :=
    (contDiff_truncatedCauchyLebesgueDensity (Real.toNNReal_pos.mpr h₀) hDensity hCutoff).continuous
  have hW := shortRangeComparisonKernelWeight_solution path position left right radius hScale amplitude source
    hWindow hDistinct hPosition
  have hWC (i : Fin n) : ContinuousOn (fun t => w t ω i) (Icc start last) :=
    (continuous_apply i).comp_continuousOn hW.continuousOn
  have hZ (i : Fin n) : ContinuousOn (fun t => position t ω i) (Icc start last) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_apply i).comp (path ω).continuous).congr fun t => by
      change path ω t i = position t.val ω i
      rw [hPosition t]
  apply continuousOn_finsetSum Finset.univ
  intro i _
  have hConv : ContinuousOn (fun t => ∑ j, (mesh * f (position t ω i - flatParticleGrid origin mesh j)) *
      w t ω j) (Icc start last) := by
    apply continuousOn_finsetSum Finset.univ
    intro j _
    exact ((hSmooth.comp_continuousOn ((hZ i).sub continuousOn_const)).const_mul mesh).mul (hWC j)
  apply (((hWC i).sub hConv).pow 2).congr
  intro s _
  have h := shortRangeKernelCauchyComparisonPaths_value_start_eq_mulVec path position r left right radius scale
    amplitude source origin mesh hDensity hCutoff h₀ (s₁ := s) ω
  have hEq : (p s).diff s ω i = w s ω i -
      ∑ j, (mesh * f (position s ω i - flatParticleGrid origin mesh j)) * w s ω j := by
    unfold ShortRangeComparisonPaths.diff
    rw [h]
    rfl
  exact congrArg (fun x : ℝ => x^2) hEq

/-- `universalityperturbation2`: average the actual initial smoothing
error using the conserved kernel evolution's energy identity. All
normalizing factors are those of the same selected path kernel. -/
theorem integral_shortRangeKernelCauchyComparisonPaths_initial_energy_mean_le
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right radius : ℕ) (hRadius : 0 < radius)
    {scale amplitude : ℝ} (hScale : 0 < scale) (hCount : scale * (n : ℝ) ≤ 1)
    (source : Fin n) (origin : ℝ) {mesh : ℝ} (hMesh : 0 < mesh)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (hNormalize : scale = (density : ℝ) * mesh)
    {s₀ a b R E : ℝ} (h₀ : 0 < s₀) (ha : start ≤ a) (hab : a < b) (hb : b ≤ last) (hE : 0 ≤ E)
    (ω : Ω) (core : Finset (Fin n))
    (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n start last)
    (hPosition : ∀ t : Icc start last, position t.val ω = path ω t)
    (hOrder : ∀ s ∈ Icc a b, StrictMono (position s ω))
    (hRigid : ∀ s ∈ Icc a b, ∀ i ∈ core, ∀ j : Fin n, Nat.dist i.val j.val ≤ radius →
      |position s ω j - flatParticleGrid origin mesh j| ≤ Real.pi * (density : ℝ) * s₀)
    (hLeft : ∀ s ∈ Icc a b, ∀ i ∈ core, R < position s ω i - origin)
    (hRight : ∀ s ∈ Icc a b, ∀ i ∈ core, R < origin + (n : ℝ) * mesh - position s ω i) :
    let p (s : ℝ) := shortRangeKernelCauchyComparisonPaths path position r left right radius scale amplitude source
      origin mesh density cutoff s₀ s
    let u := 2 * s₀ * (density : ℝ) / (cutoff : ℝ)
    let γ := Real.pi * (density : ℝ) * s₀
    let rowError := mesh * (3 * Real.exp (u * (Real.pi + 1)) / γ) +
      2 * Real.exp ((2 * s₀ * (density : ℝ) - R) / (cutoff : ℝ))
    let tailMass := (2 * (density : ℝ) * s₀ * Real.exp u / mesh) * (2 / (radius : ℝ))
    let energyCoeff := 4 * (1 + rowError) * (2 * s₀ * Real.exp u)
    let normCoeff := 4 * (rowError + tailMass)^2 + 2 * tailMass^2
    (∀ s ∈ Icc a b, ∀ i ∉ core, |(p s).diff s ω i| ≤ E) →
    (∫ s in a..b, scale * (∑ i, ((p s).diff s ω i)^2)) / (b - a) ≤
      (energyCoeff / (b - a) + normCoeff) * (scale * (∑ i, ((p a).weight a ω i)^2)) + E^2 := by
  intro p u γ rowError tailMass energyCoeff normCoeff hExterior
  let rate (t : ℝ) := shortRangeIndexRate left right radius scale (position t ω)
  let w (t : ℝ) := shortRangeComparisonKernelWeight path left right radius scale amplitude source t ω
  let Q (t : ℝ) := ∑ i, ((p t).diff t ω i)^2
  have hWindow : start ≤ last := ha.trans (hab.le.trans hb)
  have hSub := Icc_subset_Icc ha hb
  have hSol : ShortRangeSolutionOn rate w (Icc a b) := by
    have h := shortRangeComparisonKernelWeight_solution path position left right radius hScale.le
      amplitude source hWindow hDistinct hPosition
    exact fun t ht => (h t (hSub ht)).mono hSub
  have hRates (i j : Fin n) : ContinuousOn (fun t => rate t i j) (Icc a b) :=
    (continuousOn_shortRangeComparisonKernelRate path position left right radius scale hDistinct hPosition i j).mono hSub
  have hQ : IntervalIntegrable Q volume a b :=
    ((continuousOn_shortRangeKernelCauchyComparisonPaths_initial_energy path position r left right radius hScale.le
      source origin mesh hDensity hCutoff h₀ hWindow ω hDistinct hPosition).mono hSub).intervalIntegrable_of_Icc hab.le
  have hγ : 0 < γ := by unfold γ; positivity
  have hRow : 0 ≤ rowError := by unfold rowError; positivity
  have hE₁ : 0 ≤ energyCoeff := by unfold energyCoeff; positivity
  have hE₂ : 0 ≤ normCoeff := by unfold normCoeff; positivity
  have hComp (s : ℝ) (hs : s ∈ Icc a b) : Q s ≤
      energyCoeff * shortRangeDirichletEnergy (rate s) (w s) + normCoeff * (∑ i, (w s i)^2) + E^2 / scale := by
    have h := shortRangeKernelCauchyComparisonPaths_initial_energy_le path position r left right radius hRadius hScale.le
      hCount source origin hMesh hDensity hCutoff hNormalize h₀ hE ω core (hOrder s hs)
      (hRigid s hs) (hLeft s hs) (hRight s hs) (hExterior s hs)
    apply (le_of_mul_le_mul_left · hScale)
    refine h.trans_eq ?_
    change energyCoeff * (scale * shortRangeDirichletEnergy (rate s) (w s)) + normCoeff * (scale * (∑ i,(w s i)^2)) +
      E^2 = _
    rw [mul_add,mul_add,show scale * (E^2 / scale) = E^2 by field_simp]
    ring
  have hAverage := hSol.average_initialSmoothingError_le hab hRates
    (fun t _ => shortRangeIndexRate_comm left right radius scale (position t ω))
    (fun t _ => shortRangeIndexRate_nonneg left right radius hScale.le (position t ω)) hQ hE₁ hE₂ hComp
  have hScaled := mul_le_mul_of_nonneg_left hAverage hScale.le
  change (∫ t in a..b, scale * Q t) / (b - a) ≤
    (energyCoeff / (b - a) + normCoeff) * (scale * (∑ i, (w a i)^2)) + E^2
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]
  refine hScaled.trans_eq ?_
  rw [mul_add,show scale * (E^2 / scale) = E^2 by field_simp]
  ring

end LevyProbe
