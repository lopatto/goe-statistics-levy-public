module

public import Comparison.SingleSiteResolvent
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Site derivatives from the exact finite resolvent identity. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology ContDiff

namespace LevyProbe

private theorem addAtSite_changeOrigin {n : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (s t : ℝ) : addAtSite (addAtSite x k t) k (s-t) = addAtSite x k s := by
  funext i
  by_cases hi : i = k <;> simp [addAtSite, hi]

private theorem continuous_addAtSite {n : ℕ} (x : UpperEntries n) (k : UpperIndex n) :
    Continuous (addAtSite x k) := by
  apply continuous_pi
  intro i
  by_cases hi : i = k
  · simp only [addAtSite, ite_eq_left hi]
    fun_prop
  · simp [addAtSite, hi, continuous_const]

private theorem continuous_siteResolventEntry {n : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (i j : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    Continuous (fun h => resolventEntry (addAtSite x k h) i j E η) :=
  (continuous_resolventEntry i j E η hη).comp (continuous_addAtSite x k)

/-- `sqf`: differentiating along a single real symmetric site inserts the site
matrix between two resolvents, with coefficient minus one. -/
theorem hasDerivAt_resolventEntry_addAtSite {n : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (i j : Fin n) (E η : ℝ) (hη : η ≠ 0) (t : ℝ) :
    let G := resolventMatrix (addAtSite x k t) E η
    HasDerivAt (fun h => resolventEntry (addAtSite x k h) i j E η) (-(G * siteMatrix k * G) i j) t := by
  intro G
  let R (h : ℝ) := resolventMatrix (addAtSite x k h) E η
  let K (h : ℝ) := (G * siteMatrix k * R h) i j
  have hK : Continuous K := by
    dsimp only [K]
    simp_rw [mul_siteMatrix_mul_apply]
    have hcont (a b : Fin n) : Continuous (fun h => R h a b) :=
      continuous_siteResolventEntry x k a b E η hη
    apply Continuous.add (continuous_const.mul (hcont _ _))
    by_cases hk : k.1.1 = k.1.2
    · simpa [hk] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    · simp only [ite_eq_right hk]
      exact continuous_const.mul (hcont k.1.1 j)
  apply hasDerivAt_iff_tendsto_slope.2
  refine (hK.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hne : h ≠ t := hh
  have hstep := resolventMatrix_addAtSite_sub (addAtSite x k t) k (h-t) E η hη
  rw [addAtSite_changeOrigin] at hstep
  have heq : R h i j - G i j = -((h-t : ℝ) : ℂ) * K h := by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun m : Matrix (Fin n) (Fin n) ℂ => m i j) hstep
  change -K h = slope (fun h => R h i j) t h
  rw [slope_def_module, heq, RCLike.real_smul_eq_coe_mul]
  change -K h = (((h-t)⁻¹ : ℝ) : ℂ) * (-((h-t : ℝ) : ℂ) * K h)
  rw [Complex.ofReal_inv]
  have hdiff : ((h-t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
  field_simp

private theorem hasDerivAt_matrixMul_apply {n : ℕ}
    {A B : ℝ → Matrix (Fin n) (Fin n) ℂ} {A' B' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hA : ∀ a b, HasDerivAt (fun h => A h a b) (A' a b) t)
    (hB : ∀ a b, HasDerivAt (fun h => B h a b) (B' a b) t) (i j : Fin n) :
    HasDerivAt (fun h => (A h * B h) i j) ((A' * B t + A t * B' : Matrix (Fin n) (Fin n) ℂ) i j) t := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, add_comm] using
    HasDerivAt.fun_sum (u := Finset.univ)
      (fun a _ => (hA i a).fun_mul (hB a j))

/-- `sqf`: the matrix coefficient in the one-site expansion of order m. -/
def siteResolventPower {n : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (E η : ℝ) (m : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  let G := resolventMatrix (addAtSite x k t) E η
  (G * siteMatrix k)^m * G

private theorem hasDerivAt_siteResolventPower {n : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (E η : ℝ) (hη : η ≠ 0) (t : ℝ) (m : ℕ) (i j : Fin n) :
    HasDerivAt (fun h => siteResolventPower x k E η m h i j)
      (-((m+1 : ℕ) : ℂ) * siteResolventPower x k E η (m+1) t i j) t := by
  let S := siteMatrix k
  let G (h : ℝ) := resolventMatrix (addAtSite x k h) E η
  let P (h : ℝ) := G h * S
  let K (l : ℕ) (h : ℝ) := siteResolventPower x k E η l h
  let dG : Matrix (Fin n) (Fin n) ℂ := -(P t * G t)
  have hg (i j : Fin n) : HasDerivAt (fun h => G h i j) (dG i j) t := by
    exact hasDerivAt_resolventEntry_addAtSite x k i j E η hη t
  have hP (i j : Fin n) : HasDerivAt (fun h => P h i j) ((dG * S) i j) t := by
    have hc (i j : Fin n) : HasDerivAt (fun _ : ℝ => S i j) ((0 : Matrix (Fin n) (Fin n) ℂ) i j) t := by
      simpa only [Matrix.zero_apply] using hasDerivAt_const t (S i j)
    simpa only [P, Matrix.mul_zero, add_zero] using hasDerivAt_matrixMul_apply hg hc i j
  have hpow (l : ℕ) (h : ℝ) : P h * K l h = K (l+1) h := by
    change P h * (P h ^ l * G h) = P h ^ (l+1) * G h
    rw [pow_succ']
    exact (mul_assoc (P h) (P h ^ l) (G h)).symm
  have hdP : dG * S = -(P t * P t) := by
    dsimp [dG, P]
    noncomm_ring
  change HasDerivAt (fun h => K m h i j) (-((m+1 : ℕ) : ℂ) * K (m+1) t i j) t
  induction m generalizing i j with
  | zero =>
    simpa [K, G, P, S, siteResolventPower, dG, Matrix.neg_apply] using hg i j
  | succ m hm =>
    let c : ℂ := -((m+1 : ℕ) : ℂ)
    have hcm (i j : Fin n) : HasDerivAt (fun h => K m h i j) ((c • K (m+1) t) i j) t := by
      simpa only [Matrix.smul_apply, smul_eq_mul, c] using hm i j
    have h := hasDerivAt_matrixMul_apply hP hcm i j
    have hvalue : (dG * S) * K m t + P t * (c • K (m+1) t) =
        (-((m+2 : ℕ) : ℂ)) • K (m+2) t := by
      rw [hdP, neg_mul, mul_assoc, hpow, hpow, Matrix.mul_smul, hpow]
      rw [← neg_one_smul ℂ (K (m+2) t), ← add_smul]
      congr 1
      dsimp [c]
      push_cast
      ring
    simpa only [hpow, hvalue, Matrix.smul_apply, smul_eq_mul, Nat.succ_eq_add_one, Nat.reduceAdd] using h

/-- `sqf`: the sign and factorial in every real site derivative are exact. -/
theorem iteratedDeriv_resolventEntry_addAtSite {n : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (i j : Fin n) (E η : ℝ) (hη : η ≠ 0) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun h => resolventEntry (addAtSite x k h) i j E η) t =
      (-1 : ℂ)^m * (m.factorial : ℂ) * siteResolventPower x k E η m t i j := by
  induction m generalizing t with
  | zero => simp [siteResolventPower, resolventMatrix]
  | succ m hm =>
    rw [iteratedDeriv_succ, funext hm]
    have h := (hasDerivAt_siteResolventPower x k E η hη t m i j).const_mul
      ((-1 : ℂ)^m * (m.factorial : ℂ))
    rw [h.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

/-- `sqf`: the finite resolvent is smooth along a site update at every
nonreal spectral parameter. -/
theorem contDiff_resolventEntry_addAtSite {n : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (i j : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    ContDiff ℝ ∞ (fun h => resolventEntry (addAtSite x k h) i j E η) := by
  apply contDiff_infty.2
  intro d
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _
  have h := funext (iteratedDeriv_resolventEntry_addAtSite x k i j E η hη m)
  rw [h]
  intro t
  exact ((hasDerivAt_siteResolventPower x k E η hη t m i j).const_mul
    ((-1 : ℂ)^m * (m.factorial : ℂ))).differentiableAt

/-- `l:RUresolvent`: quantitative derivatives of a single resolvent entry,
with the factorial from differentiation and the rank-two site insertion cost. -/
theorem norm_iteratedDeriv_resolventEntry_addAtSite_le {n : ℕ} (x : UpperEntries n)
    (k : UpperIndex n) (i j : Fin n) (E η : ℝ) (hη : η ≠ 0) (m : ℕ) (t : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hG : ∀ i j, ‖resolventEntry (addAtSite x k t) i j E η‖ ≤ B) :
    ‖iteratedDeriv m (fun h => resolventEntry (addAtSite x k h) i j E η) t‖ ≤
      (m.factorial : ℝ) * (2 * B)^m * B := by
  rw [iteratedDeriv_resolventEntry_addAtSite _ _ _ _ _ _ hη, norm_mul, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_siteResolventCoefficient_le (resolventMatrix (addAtSite x k t) E η) k hB hG m i j)
    (Nat.cast_nonneg _)

end LevyProbe
