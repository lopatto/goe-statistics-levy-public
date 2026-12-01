module

public import Gaussian.TruncatedCauchyComparisonProfile
import Gaussian.TimeSpaceTaylor
import TauCeti.Analysis.Calculus.Taylor.Basic

/-! Uniform Taylor estimates for random finite cutoff smoothing.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal ContDiff Topology

namespace LevyProbe

variable {Ω ι : Type*}

/-- A lower bound on the age and a bound on the total absolute weight
control all derivatives used in the comparison-energy mesh. -/
theorem exists_abs_truncatedCauchyFiniteSmoothingMixedPartial_le_of_mass (sites : Finset ι)
    (centers : ι → ℝ) {density cutoff : ℝ≥0} {lower W : ℝ}
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) (hLower : 0 < lower) (hW : 0 ≤ W) :
    ∃ M ≥ 1, ∀ weights : ι → ℝ, (∑ j ∈ sites, |weights j|) ≤ W →
      ∀ m k : ℕ, m ≤ 2 → k ≤ 3 → ∀ t x : ℝ, lower ≤ t →
        |truncatedCauchyFiniteSmoothingMixedPartial sites centers weights density cutoff m k t x| ≤ M := by
  choose B hB using fun m k : ℕ => exists_abs_truncatedCauchyMixedPartial_le hLower hDensity hCutoff m k
  let C := ∑ p : Fin 3 × Fin 4, B p.1 p.2
  have hC : 0 ≤ C := Finset.sum_nonneg fun p _ => (hB p.1 p.2).1
  let M := 1+W*C
  refine ⟨M,by dsimp only [M]; linarith only [mul_nonneg hW hC],?_⟩
  intro weights hMass m k hm hk t x ht
  let p : Fin 3 × Fin 4 := (⟨m,by omega⟩,⟨k,by omega⟩)
  have hBC : B m k ≤ C := by
    exact Finset.single_le_sum (f := fun q : Fin 3 × Fin 4 => B q.1 q.2)
      (fun q _ => (hB q.1 q.2).1) (Finset.mem_univ p)
  unfold truncatedCauchyFiniteSmoothingMixedPartial
  calc
    _ ≤ ∑ j ∈ sites, |weights j * truncatedCauchyMixedPartial density cutoff m k t (x-centers j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ sites, |weights j| *B m k := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hB m k).2 t (x-centers j) ht) (abs_nonneg _)
    _ = (∑ j ∈ sites, |weights j|)*B m k := (Finset.sum_mul _ _ _).symm
    _ ≤ W*C := mul_le_mul hMass hBC (hB m k).1 hW
    _ ≤ M := by dsimp only [M]; linarith

/-- `universalityperturbation2`: the actual finite Cauchy smoothing in
(3.100) satisfies all pointwise Taylor conditions of the comparison
energy mesh (3.121), uniformly in the realization under a mass bound. -/
theorem exists_truncatedCauchyComparisonProfile_TaylorOn (sites : Finset ι)
    (centers : ι → ℝ) (weights : Ω → ι → ℝ) {density cutoff : ℝ≥0} {lower s₀ s₁ a b W : ℝ}
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) (hLower : 0 < lower) (hW : 0 ≤ W)
    (hAgeStart : lower ≤ a-s₁+s₀) :
    ∃ M ≥ 1, ∀ w : Ω, (∑ j ∈ sites, |weights w j|) ≤ W →
      ShortRangeComparisonProfileTaylorOn
        (truncatedCauchyComparisonProfile sites centers weights density cutoff lower s₀ s₁) a b M w := by
  obtain ⟨M,hM,hBound⟩ := exists_abs_truncatedCauchyFiniteSmoothingMixedPartial_le_of_mass
    sites centers hDensity hCutoff hLower hW
  let P := truncatedCauchyComparisonProfile sites centers weights density cutoff lower s₀ s₁
  let F := truncatedCauchyComparisonMixedPartial sites centers weights density cutoff lower s₀ s₁
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine ⟨M,hM,fun w hMass => ?_⟩
  have hAge (t : ℝ) (ht : t ∈ Icc a b) : lower ≤ t-s₁+s₀ := by
    linarith only [ht.1,hAgeStart]
  have hLocal {m k : ℕ} (hm : m ≤ 2) (hk : k ≤ 3) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      |F m k t w x| ≤ M := by
    unfold F
    rw [truncatedCauchyComparisonMixedPartial_eq_of_lower_le sites centers weights density cutoff hLower.le (hAge t ht)]
    exact hBound (weights w) hMass m k hm hk (t-s₁+s₀) x (hAge t ht)
  have hDSpace (m k : ℕ) (t x : ℝ) : HasDerivAt (F m k t w) (F m (k+1) t w x) x :=
    hasDerivAt_space_truncatedCauchyComparisonMixedPartial sites centers weights hDensity hCutoff hLower m k t w x
  have hDTime (m k : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      HasDerivAt (fun r => F m k r w x) (F (m+1) k t w x) t :=
    hasDerivAt_time_truncatedCauchyComparisonMixedPartial sites centers weights
      hDensity hCutoff hLower (hAge t ht) m k w x
  have hDSpatial (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ 3 (P.value t w) := by
    rw [show P.value t w = _ from truncatedCauchyComparisonProfile_value_eq
      sites centers weights density cutoff hLower.le (hAge t ht) w]
    exact (contDiff_truncatedCauchyFiniteSmoothing sites centers (weights w)
      (Real.toNNReal_pos.mpr (hLower.trans_le (hAge t ht))) hDensity hCutoff).of_le (by simp)
  have hIter (k : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      iteratedDeriv k (P.value t w) x = F 0 k t w x := by
    rw [show P.value t w = _ from truncatedCauchyComparisonProfile_value_eq
      sites centers weights density cutoff hLower.le (hAge t ht) w,
      iteratedDeriv_truncatedCauchyFiniteSmoothing sites centers (weights w)
        (Real.toNNReal_pos.mpr (hLower.trans_le (hAge t ht))) hDensity hCutoff]
    unfold F
    rw [truncatedCauchyComparisonMixedPartial_eq_of_lower_le sites centers weights density cutoff hLower.le (hAge t ht)]
    simp only [truncatedCauchyFiniteSmoothingMixedPartial,truncatedCauchyMixedPartial_zero_time]
  have hGrad (t x : ℝ) : deriv (P.value t w) x = P.grad t w x := (hDSpace 0 0 t x).deriv
  have hHess (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      deriv (deriv (P.value t w)) x = P.hess t w x := by
    have h := hIter 2 t ht x
    rwa [iteratedDeriv_succ,iteratedDeriv_one] at h
  have hSegment {t T : ℝ} (ht : t ∈ Icc a b) (hT : T ∈ Icc t b) : Icc t T ⊆ Icc a b :=
    fun z hz => ⟨ht.1.trans hz.1,hz.2.trans hT.2⟩
  have hTimeInc {t T : ℝ} (ht : t ∈ Icc a b) (hT : T ∈ Icc t b) (y : ℝ) :
      |P.value T w y-P.value t w y| ≤ M*(T-t) := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hDTime 0 0 s (hSegment ht hT hs) y).hasDerivWithinAt)
      (fun s hs => by
        simpa only [Real.norm_eq_abs] using
          (hLocal (m := 1) (k := 0) (by decide) (by decide) s (hSegment ht hT hs) y))
      (convex_Icc t T) (show t ∈ Icc t T from ⟨le_rfl,hT.1⟩) (show T ∈ Icc t T from ⟨hT.1,le_rfl⟩)
    change |F 0 0 T w y-F 0 0 t w y| ≤ M*(T-t)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hT.1)] using h
  have hSpaceInc (t : ℝ) (ht : t ∈ Icc a b) (x y : ℝ) : |P.value t w y-P.value t w x| ≤ M*|y-x| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hDSpace 0 0 t z).hasDerivWithinAt)
      (fun z _ => by
        simpa only [Real.norm_eq_abs] using (hLocal (m := 0) (k := 1) (by decide) (by decide) t ht z))
      (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
    change |F 0 0 t w y-F 0 0 t w x| ≤ M*|y-x|
    simpa only [Real.norm_eq_abs] using h
  have hSpaceLinear (t : ℝ) (ht : t ∈ Icc a b) (x y : ℝ) :
      |P.value t w y-P.value t w x-P.grad t w x*(y-x)| ≤ M*(y-x)^2 := by
    have hTaylor := TauCeti.abs_sub_taylorWithinEval_le (n := 1) (x₀ := x) (x := y)
      (fun _ _ => ((hDSpatial t ht).of_le (by norm_num)).contDiffAt)
      (fun z _ => by rw [hIter 2 t ht]; exact hLocal (m := 0) (k := 2) (by decide) (by decide) t ht z)
    have hPoly : taylorWithinEval (P.value t w) 1 univ x y = P.value t w x+P.grad t w x*(y-x) := by
      rw [← hGrad]
      simp [taylorWithinEval_succ,taylor_within_zero_eval,iteratedDeriv_one,smul_eq_mul,mul_comm]
    rw [hPoly] at hTaylor
    norm_num [Nat.factorial] at hTaylor
    rw [show P.value t w y-P.value t w x-P.grad t w x*(y-x) =
      P.value t w y-(P.value t w x+P.grad t w x*(y-x)) by ring]
    exact hTaylor.trans (by nlinarith only [mul_nonneg hM₀ (sq_nonneg (y-x))])
  refine ⟨fun t ht x => hLocal (m := 0) (k := 1) (by decide) (by decide) t ht x,
    fun t ht x => hLocal (m := 0) (k := 2) (by decide) (by decide) t ht x,?_,?_,?_⟩
  · intro t ht T hT x y
    change |P.value T w y-P.value t w x| ≤ _
    rw [show P.value T w y-P.value t w x =
      (P.value T w y-P.value t w y)+(P.value t w y-P.value t w x) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (hTimeInc ht hT y) (hSpaceInc t ht x y))).trans_eq (by ring)
  · intro t ht T hT x y
    change |P.value T w y-P.value t w x-P.grad t w x*(y-x)| ≤ _
    rw [show P.value T w y-P.value t w x-P.grad t w x*(y-x) =
      (P.value T w y-P.value t w y)+(P.value t w y-P.value t w x-P.grad t w x*(y-x)) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (hTimeInc ht hT y) (hSpaceLinear t ht x y))).trans_eq (by ring)
  · intro t ht T hT x y
    have h := abs_time_space_taylorRemainder_le (f := fun s => P.value s w)
      (ft := fun s => P.timeDeriv s w) (ftt := fun s => F 2 0 s w) (ftx := fun s => F 1 1 s w)
      (t := t) (T := T) (x := x) (y := y) (Mtt := M) (Mtx := M) (Mxxx := M) hT.1
      (fun s hs => hDTime 0 0 s (hSegment ht hT hs) y) (fun s hs => hDTime 1 0 s (hSegment ht hT hs) y)
      (fun z _ => hDSpace 1 0 t z) (hDSpatial t ht)
      (fun s hs => hLocal (m := 2) (k := 0) (by decide) (by decide) s (hSegment ht hT hs) y)
      (fun z _ => hLocal (m := 1) (k := 1) (by decide) (by decide) t ht z)
      (fun z _ => by rw [hIter 3 t ht]; exact hLocal (m := 0) (k := 3) (by decide) (by decide) t ht z)
    rw [hGrad,hHess t ht] at h
    exact h.trans (by nlinarith only [mul_nonneg hM₀ (pow_nonneg (abs_nonneg (y-x)) 3)])

end LevyProbe
