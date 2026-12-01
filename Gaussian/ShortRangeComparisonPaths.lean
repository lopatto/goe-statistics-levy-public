module

public import Gaussian.ShortRangeComparisonEnergyGrid
public import Gaussian.ShortRangeComparisonStepResidual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The amplitude, particle path, and smooth profile in the comparison energy. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- Smooth comparison profile with the derivatives entering the energy. -/
structure ShortRangeComparisonProfile (Ω : Type*) where
  value : ℝ → Ω → ℝ → ℝ
  timeDeriv : ℝ → Ω → ℝ → ℝ
  grad : ℝ → Ω → ℝ → ℝ
  hess : ℝ → Ω → ℝ → ℝ

/-- Uniform old-point Taylor bounds for one realization of the smooth profile. -/
structure ShortRangeComparisonProfileTaylorOn {Ω : Type*} (f : ShortRangeComparisonProfile Ω)
    (a b M : ℝ) (ω : Ω) : Prop where
  gradBound : ∀ t ∈ Icc a b, ∀ x, |f.grad t ω x| ≤ M
  hessBound : ∀ t ∈ Icc a b, ∀ x, |f.hess t ω x| ≤ M
  lipschitz : ∀ t ∈ Icc a b, ∀ T ∈ Icc t b, ∀ x y,
    |f.value T ω y - f.value t ω x| ≤ M*((T-t) + |y-x|)
  linear : ∀ t ∈ Icc a b, ∀ T ∈ Icc t b, ∀ x y,
    |f.value T ω y - f.value t ω x - f.grad t ω x*(y-x)| ≤ M*((T-t)+(y-x)^2)
  quadratic : ∀ t ∈ Icc a b, ∀ T ∈ Icc t b, ∀ x y,
    |f.value T ω y - f.value t ω x - f.timeDeriv t ω x*(T-t) - f.grad t ω x*(y-x) -
      f.hess t ω x*(y-x)^2/2| ≤ M*((T-t)^2+(T-t)*|y-x| + |y-x|^3)

/-- The amplitude and particle dynamics on one probability space. -/
structure ShortRangeComparisonPaths (Ω ι : Type*) where
  weight : ℝ → Ω → ι → ℝ
  position : ℝ → Ω → ι → ℝ
  amplitudeDrift : ℝ → Ω → ι → ℝ
  particleDrift : ℝ → Ω → ι → ℝ
  profile : ShortRangeComparisonProfile Ω

namespace ShortRangeComparisonPaths

variable {Ω ι : Type*} (p : ShortRangeComparisonPaths Ω ι)

def value (t : ℝ) (ω : Ω) (i : ι) : ℝ := p.profile.value t ω (p.position t ω i)
def timeDeriv (t : ℝ) (ω : Ω) (i : ι) : ℝ := p.profile.timeDeriv t ω (p.position t ω i)
def grad (t : ℝ) (ω : Ω) (i : ι) : ℝ := p.profile.grad t ω (p.position t ω i)
def hess (t : ℝ) (ω : Ω) (i : ι) : ℝ := p.profile.hess t ω (p.position t ω i)
def diff (t : ℝ) (ω : Ω) (i : ι) : ℝ := p.weight t ω i-p.value t ω i

def drift [Fintype ι] (scale σ t : ℝ) (ω : Ω) : ℝ :=
  scale*∑ i, shortRangeComparisonEnergyCellDrift (p.diff t ω i) (p.timeDeriv t ω i) (p.grad t ω i)
    (p.hess t ω i) (p.amplitudeDrift t ω i) (p.particleDrift t ω i) σ

def quadraticCoeff (scale σ t : ℝ) (ω : Ω) (i : ι) : ℝ :=
  shortRangeComparisonEnergyQuadraticCoeff scale (p.diff t ω i) (p.grad t ω i) (p.hess t ω i) σ

/-- Exact time-integrated equations for the amplitude and the moving point. -/
structure IntegratedOn (B : ι → ℝ≥0 → Ω → ℝ) (σ : ℝ) (a b : ℝ≥0) (ω : Ω) : Prop where
  weightEq : ∀ s t : ℝ≥0, a ≤ s → s ≤ t → t ≤ b → ∀ i,
    p.weight t ω i-p.weight s ω i = ∫ u in (s:ℝ)..t, p.amplitudeDrift u ω i
  positionEq : ∀ s t : ℝ≥0, a ≤ s → s ≤ t → t ≤ b → ∀ i,
    p.position t ω i-p.position s ω i = σ*(B i t ω-B i s ω)+(∫ u in (s:ℝ)..t, p.particleDrift u ω i)

/-- The scalar error in the mesh comparison-energy expansion. -/
def cellError (σ s t noise : ℝ) (ω : Ω) (i : ι) : ℝ :=
  let Δ := t-s
  let g := p.grad s ω i
  let H := p.hess s ω i
  let fD := p.timeDeriv s ω i+g*p.particleDrift s ω i+H*σ^2/2
  let fB := g*σ*noise+(H*σ^2/2)*(noise^2-Δ)
  let V := p.diff t ω i-p.diff s ω i
  2*|p.diff s ω i| * (|p.weight t ω i-p.weight s ω i-p.amplitudeDrift s ω i*Δ| +
    |p.value t ω i-p.value s ω i-fD*Δ-fB|) + |V+g*σ*noise| * |V-g*σ*noise|

theorem cellError_nonneg (σ s t noise : ℝ) (ω : Ω) (i : ι) : 0 ≤ p.cellError σ s t noise ω i := by
  unfold cellError
  positivity

/-- Bounded comparison paths reduce each Taylor error to the integrated
amplitude and positional drift residuals already controlled in expectation. -/
theorem cellError_le_weightedStepResidual {B : ι → ℝ≥0 → Ω → ℝ}
    {σ M : ℝ} {a b s t : ℝ≥0} {ω : Ω} (hM : 1 ≤ M) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hWidth : (t:ℝ)-s ≤ 1) (hEq : p.IntegratedOn B σ a b ω)
    (hProfile : ShortRangeComparisonProfileTaylorOn p.profile a b M ω)
    (hDiff : ∀ u ∈ Icc (a:ℝ) b, ∀ i, |p.diff u ω i| ≤ M)
    (hAmplitude : ∀ u ∈ Icc (a:ℝ) b, ∀ i, |p.amplitudeDrift u ω i| ≤ M)
    (hParticle : ∀ u ∈ Icc (a:ℝ) b, ∀ i, |p.particleDrift u ω i| ≤ M) (i : ι) :
    let noise := B i t ω-B i s ω
    let V := ∫ u in (s:ℝ)..t, p.amplitudeDrift u ω i
    let A := ∫ u in (s:ℝ)..t, p.particleDrift u ω i
    p.cellError σ s t noise ω i ≤ (2*M^2+2*(2*M+M^2)^2)*shortRangeWeightedStepResidual
      ((t:ℝ)-s) V (p.amplitudeDrift s ω i) (σ*noise) A (p.particleDrift s ω i) := by
  intro noise V A
  have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
  have hs : (s:ℝ) ∈ Icc (a:ℝ) b := ⟨by exact_mod_cast has,by exact_mod_cast hst.trans htb⟩
  have ht : (t:ℝ) ∈ Icc (s:ℝ) b := ⟨hst',by exact_mod_cast htb⟩
  have hEqV : p.weight t ω i-p.weight s ω i = V := hEq.weightEq s t has hst htb i
  have hEqA : p.position t ω i-p.position s ω i = σ*noise+A := hEq.positionEq s t has hst htb i
  have hIntegral (g : ℝ → ℝ) (h : ∀ u ∈ Icc (a:ℝ) b, |g u| ≤ M) :
      |∫ u in (s:ℝ)..t, g u| ≤ M*((t:ℝ)-s) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (f := g)
      (a := (s:ℝ)) (b := (t:ℝ)) fun u hu => by
        rw [uIoc_of_le hst'] at hu
        rw [Real.norm_eq_abs]
        exact h u ⟨hs.1.trans hu.1.le,hu.2.trans ht.2⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst')] using hh
  have hV : |V| ≤ M*((t:ℝ)-s) := hIntegral _ fun u hu => hAmplitude u hu i
  have hA : |A| ≤ M*((t:ℝ)-s) := hIntegral _ fun u hu => hParticle u hu i
  have hLin := hProfile.linear s hs t ht (p.position s ω i) (p.position t ω i)
  have hVal := hProfile.lipschitz s hs t ht (p.position s ω i) (p.position t ω i)
  have hQuad := hProfile.quadratic s hs t ht (p.position s ω i) (p.position t ω i)
  rw [hEqA] at hLin hVal hQuad
  have h := shortRangeComparisonEnergyStepError_le (d := p.amplitudeDrift s ω i)
    (r := p.particleDrift s ω i) hM (sub_nonneg.mpr hst') hWidth hV hA
    (hDiff s hs i) (hProfile.gradBound s hs (p.position s ω i))
    (hProfile.hessBound s hs (p.position s ω i)) hVal hLin hQuad
  unfold cellError
  dsimp only
  rw [hEqV,show p.diff t ω i-p.diff s ω i = V-(p.value t ω i-p.value s ω i) by
    unfold diff
    linarith only [hEqV]]
  exact h

end ShortRangeComparisonPaths
end LevyProbe
