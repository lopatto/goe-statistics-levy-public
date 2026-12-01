module

public import Gaussian.ShortRangeComparisonNativeKernelWindows
public import Gaussian.ShortRangeComparisonActualPathData

/-! The samplewise conditions used on the native homogenization event. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal

namespace LevyProbe

/-- The samplewise data supplied by the original shortened flow, its
measured classical reference, and the four directed finite-speed
estimates. The positions are the evaluations of the selected path. -/
structure ShortRangeComparisonNativeGood {n : ℕ} {last : ℝ}
    (path : ShortRangeParticlePath n 0 last) (r force reference : ℝ → Fin n → ℝ)
    (left right : Fin n) (center : Fin n) (outerLeft outerRight : ℕ)
    (ω₁ ωℓ ωA ε₂ η ρ floor cap rigidWide rigidFlat : ℝ) : Prop where
  distinct : path ∈ shortRangeDistinctParticlePaths n 0 last
  order : ∀ t : Icc (0:ℝ) last, StrictMono (path t)
  driftContinuous : ∀ i, ContinuousOn (fun t => r t i) (Icc (0:ℝ) last)
  wideRigid : ∀ t : Icc (0:ℝ) last, ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight →
    |path t i-reference t.val i| ≤ rigidWide*(n:ℝ)^(η-1)
  flatRigid : ∀ t : Icc (0:ℝ) last, ∀ i : Fin n,
    Nat.dist i.val center.val ≤ ⌊(n:ℝ)^ωA⌋₊+⌊(n:ℝ)^ωℓ⌋₊ →
    |path t i-flatParticleGrid (-(center.val:ℝ)*((n:ℝ)*ρ)⁻¹) (((n:ℝ)*ρ)⁻¹) i| ≤
      rigidFlat*(n:ℝ)^η/(n:ℝ)
  outerRigid : ∀ t : Icc (0:ℝ) last, ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight →
    |path t i-reference t.val i| ≤ (rigidFlat*(n:ℝ)^η/(n:ℝ))*((((n:ℝ)*cap)⁻¹)/(((n:ℝ)*ρ)⁻¹))
  spacing : ∀ t : Icc (0:ℝ) last, ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
    ((n:ℝ)*cap)⁻¹*(Nat.dist i.val j.val:ℝ) ≤ |reference t.val i-reference t.val j| ∧
      |reference t.val i-reference t.val j| ≤ ((n:ℝ)*floor)⁻¹*(Nat.dist i.val j.val:ℝ)
  drift : ∀ t : Icc (0:ℝ) last, ∀ i : Fin n,
    r t.val i = (n:ℝ)⁻¹*(∑ j ∈ shortRangeIndexNeighbors left.val right.val ⌊(n:ℝ)^ωℓ⌋₊ i, (path t i-path t j)⁻¹)+force t.val i
  forceCore : ∀ t : Icc (0:ℝ) last, ∀ i : Fin n,
    i.val ∈ Icc (center.val-⌊(n:ℝ)^ωA⌋₊) (center.val+⌊(n:ℝ)^ωA⌋₊) → force t.val i = 0
  forceBound : ∀ t : Icc (0:ℝ) last, ∀ i : Fin n, |force t.val i| ≤ (n:ℝ)^(4:ℝ)
  largeTail :
    let ell := ⌊(n:ℝ)^ωℓ⌋₊
    let speed := ⌊(n:ℝ)^(ωℓ+η)⌋₊
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val ell (n:ℝ)⁻¹ path)
    ShortRangeDirectedTailOn 0 last ell center.val ⌊(n:ℝ)^ωA⌋₊ speed ((n:ℝ)^(-(13:ℝ))) U
  smallTail : ∀ k : Fin 3,
    let v := shortRangeComparisonClockExponent ω₁ ε₂ k
    let ell := ⌊(n:ℝ)^(v+η)⌋₊
    let speed := ⌊(n:ℝ)^(v+2*η)⌋₊
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val ell (n:ℝ)⁻¹ path)
    ShortRangeDirectedTailOn 0 last ell center.val ⌊(n:ℝ)^ωA⌋₊ speed ((n:ℝ)^(-(2:ℝ))) U

end LevyProbe
