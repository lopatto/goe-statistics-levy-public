module

public import Gaussian.GOERigidityAdapter
public import Gaussian.GOEConditioning
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! One-time laws for additive GOE perturbations and the real matrix Ornstein–Uhlenbeck flow. -/

@[expose] public section

noncomputable section

open MeasureTheory Rigidity

namespace LevyProbe

/-- The Ornstein–Uhlenbeck time corresponding to additive Gaussian variance time `s`. -/
def dysonOUTime (s : ℝ) : ℝ := Real.log (1+s)

/-- The scale of the Ornstein–Uhlenbeck eigenvalues at additive variance time `s`. -/
def dysonOUScale (s : ℝ) : ℝ := Real.sqrt (1+s)

theorem dysonOUTime_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ dysonOUTime s := by
  exact Real.log_nonneg (by linarith)

theorem dysonOUScale_pos {s : ℝ} (hs : 0 ≤ s) : 0 < dysonOUScale s :=
  Real.sqrt_pos.2 (by linarith)

theorem dysonOUScale_eq_exp {s : ℝ} (hs : 0 ≤ s) :
    dysonOUScale s = Real.exp (dysonOUTime s / 2) := by
  have h1 : 0 < 1+s := by linarith
  have hsq : (Real.exp (dysonOUTime s / 2)) ^ 2 = 1+s := by
    rw [pow_two, ← Real.exp_add, show dysonOUTime s / 2 + dysonOUTime s / 2 = dysonOUTime s by ring,
      dysonOUTime, Real.exp_log h1]
  exact (congrArg Real.sqrt hsq.symm).trans (Real.sqrt_sq (Real.exp_nonneg _))

theorem dysonOUScale_mul_ouA {s : ℝ} (hs : 0 ≤ s) : dysonOUScale s * ouA (dysonOUTime s) = 1 := by
  rw [dysonOUScale_eq_exp hs, ouA, ← Real.exp_add,
    show dysonOUTime s / 2 + -dysonOUTime s / 2 = 0 by ring, Real.exp_zero]

theorem dysonOUScale_mul_sqrt_ouS {s : ℝ} (hs : 0 ≤ s) :
    dysonOUScale s * Real.sqrt (ouS (dysonOUTime s)) = Real.sqrt s := by
  have h1 : 0 < 1+s := by linarith
  rw [dysonOUScale, ← Real.sqrt_mul h1.le, ouS, dysonOUTime, Real.exp_neg, Real.exp_log h1]
  congr 1
  field_simp
  ring

/-- The manuscript GOE in real self-adjoint matrix coordinates is the stationary Gaussian law. -/
theorem goe_map_ofPair_eq_gaussH (n : ℕ) :
    (goe n).map Herm.ofPair = gaussH ℝ n := by
  rw [← gbeEnsemble_prodLaw_real_eq_goe]
  exact gbeEnsemble_hermLaw n

private theorem ofPair_real_affine {n : ℕ} (a b : ℝ) (x w : UpperEntries n) :
    Herm.ofPair (a • x + b • w) = a • Herm.ofPair x + b • Herm.ofPair w := by
  apply Subtype.ext
  ext q
  rcases q with ⟨i, j, k⟩
  change (Herm.ofPair (a • x + b • w)).coord (i,j,k) =
    a * (Herm.ofPair x).coord (i,j,k) + b * (Herm.ofPair w).coord (i,j,k)
  unfold Herm.coord Herm.ofPair Rigidity.toMatrix
  by_cases hk : k = 0
  · rcases lt_trichotomy i j with _ | rfl | _
    all_goals simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk]
  · simp [hk]

/-- The additive manuscript Gaussian matrix law is the rescaled matrix OU marginal
at time `log (1+s)` from the same deterministic start. -/
theorem ouLaw_dirac_map_dysonOUScale {n : ℕ} (x : UpperEntries n) {s : ℝ} (hs : 0 ≤ s) :
    (ouLaw (gaussVar ℝ n) (Measure.dirac (Herm.ofPair x)) (dysonOUTime s)).map
        (fun y => dysonOUScale s • y) = (gaussianFrom x s).map Herm.ofPair := by
  let u := dysonOUTime s
  let c := dysonOUScale s
  let G := gaussE (Herm ℝ n) (gaussVar ℝ n)
  let h (y : Herm ℝ n × Herm ℝ n) := ouA u • y.1 + Real.sqrt (ouS u) • y.2
  let S (y : Herm ℝ n) := c • y
  let a (w : UpperEntries n) : UpperEntries n := fun i => x i + Real.sqrt s * w i
  have hG : G = (goe n).map Herm.ofPair := (goe_map_ofPair_eq_gaussH n).symm
  let : IsProbabilityMeasure G := gaussE_isProbabilityMeasure _
  have hh : Measurable h := by unfold h; fun_prop
  have hS : Measurable S := by unfold S; fun_prop
  have ha : Measurable a := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply i).const_mul _ |>.const_add _
  have hp := Herm.measurable_ofPair (𝕜 := ℝ) n
  change (((Measure.dirac (Herm.ofPair x)).prod G).map h).map S = ((goe n).map a).map Herm.ofPair
  rw [Measure.dirac_prod, Measure.map_map hS hh, Measure.map_map (hS.comp hh) measurable_prodMk_left,
    hG, Measure.map_map ((hS.comp hh).comp measurable_prodMk_left) hp, Measure.map_map hp ha]
  congr 1
  funext w
  change c • (ouA u • Herm.ofPair x + Real.sqrt (ouS u) • Herm.ofPair w) = Herm.ofPair (a w)
  rw [smul_add, smul_smul, smul_smul, dysonOUScale_mul_ouA hs, dysonOUScale_mul_sqrt_ouS hs, one_smul]
  change Herm.ofPair x + √s • Herm.ofPair w = Herm.ofPair (x + √s • w)
  simpa only [one_smul] using (ofPair_real_affine 1 (Real.sqrt s) x w).symm

/-- The additive Gaussian eigenvalue law equals the law of the OU eigenvalues scaled by
`sqrt (1+s)` at the single time `log (1+s)`. -/
theorem eigFlow_dirac_map_dysonOUScale {n : ℕ} (x : UpperEntries n) {s : ℝ} (hs : 0 ≤ s) :
    (eigFlow (Measure.dirac (Herm.ofPair x)) (dysonOUTime s)).map
        (fun y => dysonOUScale s • y) = (gaussianFrom x s).map ascendingGOEEigenvalue := by
  let c := dysonOUScale s
  have he := (continuous_eigVec (𝕜 := ℝ) n).measurable
  have hS : Measurable (fun y : Herm ℝ n => c • y) := by fun_prop
  have hscl : Measurable (fun y : Fin n → ℝ => c • y) := by fun_prop
  have hp := Herm.measurable_ofPair (𝕜 := ℝ) n
  unfold eigFlow
  rw [Measure.map_map hscl he, show (fun y : Fin n → ℝ => c • y) ∘ eigVec =
      eigVec ∘ (fun y : Herm ℝ n => c • y) from funext fun y => (eigVec_smul (dysonOUScale_pos hs) y).symm,
    ← Measure.map_map he hS, ouLaw_dirac_map_dysonOUScale x hs, Measure.map_map he hp]
  congr 1
  exact funext eigVec_ofPair_real_eq_ascendingGOEEigenvalue


private theorem gbeLaw_real_absolutelyContinuous_restrict (n : ℕ) :
    gbeLaw ℝ n ≪ (volume : Measure (Fin n → ℝ)).restrict (chamber n) := by
  rw [gbeLaw_eq_muStar, muStar]
  exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

/-- At positive variance time the ordered additive Gaussian eigenvalue law has a density
with respect to Lebesgue measure. -/
theorem gaussianFrom_ascendingLaw_absolutelyContinuous {n : ℕ} (x : UpperEntries n)
    {s : ℝ} (hs : 0 < s) :
    (gaussianFrom x s).map ascendingGOEEigenvalue ≪ (volume : Measure (Fin n → ℝ)) := by
  let ρ := Measure.dirac (Herm.ofPair x)
  let u := dysonOUTime s
  let c := dysonOUScale s
  have hu : 0 < u := Real.log_pos (by linarith)
  have hc : c ≠ 0 := (dysonOUScale_pos hs.le).ne'
  have hOU := ((eigFlow_ac ρ hu).1.trans (gbeLaw_real_absolutelyContinuous_restrict n)).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hm : Measurable (fun y : Fin n → ℝ => c • y) := by fun_prop
  rw [← eigFlow_dirac_map_dysonOUScale x hs.le]
  exact (hOU.map hm).trans (by
    change (volume : Measure (Fin n → ℝ)).map (c • ·) ≪ volume
    rw [Measure.map_addHaar_smul volume hc]
    exact Measure.smul_absolutelyContinuous)


/-- At each positive variance time the additive Gaussian spectrum is strictly ordered
almost surely. -/
theorem gaussianFrom_ae_strictMono_ascendingGOEEigenvalue {n : ℕ} (x : UpperEntries n)
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ y ∂(gaussianFrom x s), StrictMono (ascendingGOEEigenvalue y) := by
  let ρ := Measure.dirac (Herm.ofPair x)
  let u := dysonOUTime s
  let c := dysonOUScale s
  have hu : 0 < u := Real.log_pos (by linarith)
  have hc : 0 < c := dysonOUScale_pos hs.le
  have hChamber := (isOpen_chamber n).measurableSet
  have hOU : ∀ᵐ y ∂(eigFlow ρ u), y ∈ chamber n :=
    ((eigFlow_ac ρ hu).1.trans (gbeLaw_real_absolutelyContinuous_restrict n)).ae_le
      (ae_restrict_mem hChamber)
  have hm : Measurable (fun y : Fin n → ℝ => c • y) := by fun_prop
  have hAsc : Measurable (ascendingGOEEigenvalue (n := n)) :=
    Measurable.of_eval (fun i => measurable_sortedEigenvalue i.rev)
  apply (ae_map_iff hAsc.aemeasurable hChamber).mp
  rw [← eigFlow_dirac_map_dysonOUScale x hs.le]
  apply (ae_map_iff hm.aemeasurable hChamber).mpr
  filter_upwards [hOU] with y hy
  intro i j hij
  exact mul_lt_mul_of_pos_left ((show StrictMono y from hy) hij) hc

private theorem gaussH_map_dysonOUScale {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    (gaussH ℝ n).map (fun H : Herm ℝ n => dysonOUScale s • H) =
      gaussE (Herm ℝ n) ((1+s) * gaussVar ℝ n) := by
  have h1 : 0 ≤ 1+s := by linarith
  unfold gaussH gaussE dysonOUScale
  rw [Measure.map_map (by fun_prop) (by fun_prop), Real.sqrt_mul h1]
  congr 1
  funext H
  change Real.sqrt (1+s) • (Real.sqrt (gaussVar ℝ n) • H) =
    (Real.sqrt (1+s) * Real.sqrt (gaussVar ℝ n)) • H
  rw [smul_smul]

/-- The additive Gaussian flow from an independent normalized GOE has the matrix
law obtained by dilating a fresh GOE by `sqrt (1+s)`. -/
theorem gaussianMixture_goe_map_ofPair_eq_scaled_gaussH (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (gaussianMixture (goe n) s).map Herm.ofPair =
      (gaussH ℝ n).map (fun H : Herm ℝ n => dysonOUScale s • H) := by
  let v := gaussVar ℝ n
  let h (p : Herm ℝ n × Herm ℝ n) := (1 : ℝ) • p.1 + Real.sqrt s • p.2
  let a : UpperEntries n × UpperEntries n → UpperEntries n := addGaussian s
  have hv : 0 ≤ v := by dsimp [v, gaussVar]; simp [betaF]; positivity
  have ha : Measurable a := by
    unfold a addGaussian
    fun_prop
  have hh : Measurable h := by unfold h; fun_prop
  have hp := Herm.measurable_ofPair (𝕜 := ℝ) n
  have hEq : ((Herm.ofPair : UpperEntries n → Herm ℝ n) ∘ a) = h ∘ Prod.map Herm.ofPair Herm.ofPair := by
    funext p
    change Herm.ofPair (p.1 + Real.sqrt s • p.2) =
      (1 : ℝ) • Herm.ofPair p.1 + Real.sqrt s • Herm.ofPair p.2
    simpa only [one_smul] using ofPair_real_affine 1 (Real.sqrt s) p.1 p.2
  change (((goe n).prod (goe n)).map a).map Herm.ofPair = _
  rw [Measure.map_map hp ha, hEq, ← Measure.map_map hh (hp.prodMap hp),
    ← Measure.map_prod_map (goe n) (goe n) hp hp, goe_map_ofPair_eq_gaussH,
    gaussH_map_dysonOUScale hs]
  change ((gaussE (Herm ℝ n) v).prod (gaussE (Herm ℝ n) v)).map h = gaussE (Herm ℝ n) ((1+s)*v)
  unfold h
  rw [gaussE_prod_map_add hv 1 (Real.sqrt s), one_pow, Real.sq_sqrt hs]

/-- LSY (3.6). The ordered additive Gaussian spectrum from independent GOE
initial data is the normalized GOE spectrum dilated by `sqrt (1+s)`. -/
theorem gaussianMixture_goe_ascending_eq_scaled (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (gaussianMixture (goe n) s).map ascendingGOEEigenvalue =
      ((goe n).map ascendingGOEEigenvalue).map (fun y => dysonOUScale s • y) := by
  let c := dysonOUScale s
  have he := (continuous_eigVec (𝕜 := ℝ) n).measurable
  have hp := Herm.measurable_ofPair (𝕜 := ℝ) n
  have hS : Measurable (fun H : Herm ℝ n => c • H) := by fun_prop
  have hScale : Measurable (fun y : Fin n → ℝ => c • y) := by fun_prop
  have hEig : (ascendingGOEEigenvalue : UpperEntries n → Fin n → ℝ) =
      eigVec ∘ Herm.ofPair := funext fun y => (eigVec_ofPair_real_eq_ascendingGOEEigenvalue y).symm
  rw [hEig, ← Measure.map_map he hp, gaussianMixture_goe_map_ofPair_eq_scaled_gaussH n hs,
    Measure.map_map he hS, show eigVec ∘ (fun H : Herm ℝ n => c • H) =
      (fun y : Fin n → ℝ => c • y) ∘ eigVec from funext (eigVec_smul (dysonOUScale_pos hs)),
    ← Measure.map_map hScale he, ← goe_map_ofPair_eq_gaussH, Measure.map_map he hp]

end LevyProbe
