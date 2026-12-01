module

public import Gaussian.GOEAtomMoment
import Mathlib.Topology.Algebra.Order.Field

/-! Finite atom insertion expands a product measure by its coordinate
assignments. Tests vanishing on ties have no contributions above the number
of inserted atoms. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace LevyProbe

/-- The continuous or atomic factor corresponding to one coordinate. -/
def goeAtomFactor {k : ℕ} (a : Fin k → ℝ) : Option (Fin k) → Measure ℝ
  | none => volume
  | some j => Measure.dirac (a j)

instance sigmaFinite_goeAtomFactor {k : ℕ} (a : Fin k → ℝ) (i : Option (Fin k)) :
    SigmaFinite (goeAtomFactor a i) := by
  cases i <;> unfold goeAtomFactor <;> infer_instance

instance sigmaFinite_goeAtomMeasure {k : ℕ} (a : Fin k → ℝ) (t : ℝ≥0) :
    SigmaFinite (goeAtomMeasure a t) := by
  unfold goeAtomMeasure
  rw [← Measure.sum_fintype]
  change SigmaFinite (volume + Measure.sum (fun j : Fin k => t • Measure.dirac (a j)))
  infer_instance

/-- The number of coordinates assigned to one of the inserted atoms. -/
def goeAtomCount {n k : ℕ} (σ : Fin n → Option (Fin k)) : ℕ :=
  (Finset.univ.filter fun i => (σ i).isSome).card

/-- `universalityperturbation2`: the product of identically perturbed measures
is a finite sum over continuous and atomic assignments to each coordinate. -/
theorem pi_goeAtomMeasure_eq_sum {n k : ℕ} (a : Fin k → ℝ) (t : ℝ≥0) :
    Measure.pi (fun _ : Fin n => goeAtomMeasure a t) =
      ∑ σ : Fin n → Option (Fin k), (t : ℝ≥0∞) ^ goeAtomCount σ •
        Measure.pi (fun i => goeAtomFactor a (σ i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [← Measure.sum_fintype, Measure.sum_apply _ (MeasurableSet.univ_pi hs), tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi]
  let c (j : Option (Fin k)) : ℝ≥0∞ := if j.isSome then t else 1
  have hCount (σ : Fin n → Option (Fin k)) :
      (∏ i, c (σ i)) = (t : ℝ≥0∞) ^ goeAtomCount σ := by
    unfold goeAtomCount
    rw [← Finset.prod_const]
    exact (Finset.prod_filter (fun i : Fin n => (σ i).isSome) (fun _ => (t : ℝ≥0∞))).symm
  have hFactor (i : Fin n) :
      goeAtomMeasure a t (s i) = ∑ j : Option (Fin k), c j * goeAtomFactor a j (s i) := by
    rw [goeAtomMeasure, add_apply, ← Measure.sum_fintype, Measure.sum_apply _ (hs i),
      tsum_fintype, Fintype.sum_option]
    simp [c, goeAtomFactor, smul_apply]
    rfl
  simp_rw [← hCount, ← Finset.prod_mul_distrib, hFactor]
  simpa only [Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (Finset.univ : Finset (Option (Fin k)))
      (fun i j => c j * goeAtomFactor a j (s i)))

private theorem ae_eq_atom_of_assignment {n k : ℕ} (a : Fin k → ℝ)
    (σ : Fin n → Option (Fin k)) {i : Fin n} {j : Fin k} (h : σ i = some j) :
    ∀ᵐ x ∂Measure.pi (fun i => goeAtomFactor a (σ i)), x i = a j := by
  have hi : ∀ᵐ y ∂goeAtomFactor a (σ i), y = a j := by
    simp [h,goeAtomFactor]
  exact (Measure.tendsto_eval_ae_ae (μ := fun i : Fin n => goeAtomFactor a (σ i)) (i := i)).eventually hi

private theorem integral_eq_zero_of_goeAtomCount_lt {n k : ℕ} (a : Fin k → ℝ)
    (σ : Fin n → Option (Fin k)) (hCount : k < goeAtomCount σ) {f : (Fin n → ℝ) → ℝ}
    (hTie : ∀ x : Fin n → ℝ, ¬Function.Injective x → f x = 0) :
    (∫ x, f x ∂Measure.pi (fun i => goeAtomFactor a (σ i))) = 0 := by
  let s := (Finset.univ : Finset (Fin n)).filter fun i => (σ i).isSome
  let label (i : s) : Fin k := (σ i).get (Finset.mem_filter.mp i.2).2
  have hl (i : s) : σ i = some (label i) := (Option.some_get _).symm
  have hn : ¬Function.Injective label := by
    intro h
    have hcard := Fintype.card_le_of_injective label h
    rw [Fintype.card_coe, Fintype.card_fin] at hcard
    exact (not_le_of_gt hCount) hcard
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hn
  have h' : σ j = some (label i) := (hl j).trans (congrArg some hij.symm)
  have hA : (i : Fin n) ≠ j := fun h => hne (Subtype.ext h)
  have hEq : ∀ᵐ x ∂Measure.pi (fun i => goeAtomFactor a (σ i)), f x = 0 := by
    filter_upwards [ae_eq_atom_of_assignment a σ (hl i),ae_eq_atom_of_assignment a σ h'] with x h₁ h₂
    exact hTie x (fun hinj => hA (hinj (h₁.trans h₂.symm)))
  rw [integral_congr_ae hEq,integral_zero]

/-- `universalityperturbation2`: for tests vanishing on repeated coordinates,
only assignments using the maximal number of distinct inserted atoms
contribute to the leading coefficient. No density hypothesis is needed. -/
theorem tendsto_integral_pi_goeAtomMeasure_scaled {n k : ℕ} (a : Fin k → ℝ)
    (f : (Fin n → ℝ) → ℝ) (hTie : ∀ x, ¬Function.Injective x → f x = 0)
    (hInt : ∀ σ : Fin n → Option (Fin k),
      Integrable f (Measure.pi (fun i => goeAtomFactor a (σ i)))) :
    Tendsto (fun t : ℝ => (∫ x, f x ∂Measure.pi (fun _ : Fin n => goeAtomMeasure a t.toNNReal)) /
      t ^ k) atTop (𝓝 (∑ σ : Fin n → Option (Fin k),
        if goeAtomCount σ = k then ∫ x, f x ∂Measure.pi (fun i => goeAtomFactor a (σ i)) else 0)) := by
  let I (σ : Fin n → Option (Fin k)) : ℝ := ∫ x, f x ∂Measure.pi (fun i => goeAtomFactor a (σ i))
  let G (t : ℝ) (σ : Fin n → Option (Fin k)) : ℝ := (t ^ goeAtomCount σ / t ^ k) * I σ
  have hG (σ : Fin n → Option (Fin k)) :
      Tendsto (fun t => G t σ) atTop (𝓝 (if goeAtomCount σ = k then I σ else 0)) := by
    rcases lt_trichotomy (goeAtomCount σ) k with hlt | heq | hgt
    · simp only [hlt.ne,ite_false]
      have hp : 0 < k - goeAtomCount σ := Nat.sub_pos_of_lt hlt
      have hLim := (tendsto_inv_atTop_zero.pow (k - goeAtomCount σ)).mul_const (I σ)
      rw [zero_pow hp.ne',zero_mul] at hLim
      refine hLim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hpow : t ^ k = t ^ goeAtomCount σ * t ^ (k - goeAtomCount σ) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      unfold G
      rw [hpow, inv_pow]
      field_simp [ht.ne']
    · simp only [heq,ite_true]
      refine (tendsto_const_nhds : Tendsto (fun _ : ℝ => I σ) atTop (𝓝 (I σ))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [G, heq, pow_ne_zero _ ht.ne']
    · have hz : I σ = 0 := integral_eq_zero_of_goeAtomCount_lt a σ hgt hTie
      simp [G,hz]
  refine (tendsto_finsetSum Finset.univ (fun σ _ => hG σ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hS (σ : Fin n → Option (Fin k)) (_ : σ ∈ (Finset.univ : Finset (Fin n → Option (Fin k)))) :
      Integrable f ((t.toNNReal : ℝ≥0∞) ^ goeAtomCount σ •
        Measure.pi (fun i => goeAtomFactor a (σ i))) :=
    (hInt σ).smul_measure (by simp)
  rw [pi_goeAtomMeasure_eq_sum,integral_finsetSum_measure hS,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_smul_measure, ENNReal.toReal_pow, ENNReal.coe_toReal, Real.coe_toNNReal t ht.le, smul_eq_mul]
  unfold G I
  ring

end LevyProbe
