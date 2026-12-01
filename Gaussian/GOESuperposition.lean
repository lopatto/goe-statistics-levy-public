module

public import Gaussian.GOEOrderedDensity
public import Gaussian.GOESortedDensity
public import Gaussian.GOETupleProduct
public import Gaussian.GOEDecimationVandermonde
public import Gaussian.GOEShuffles

/-! The joint density of the ordered superposition of two adjacent-size oscillator GOEs. -/

@[expose] public section

noncomputable section

open Equiv Filter Matrix MeasureTheory Set Set.powersetCard
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The exact ordered superposition of independent GOE oscillator spectra of sizes `n` and `n+1`. -/
def orderedGoeSuperposition (n : ℕ) : Measure (Fin (n + (n + 1)) → ℝ) :=
  (((orderedGoeOscillatorLaw n).prod (orderedGoeOscillatorLaw (n + 1))).map
    (tupleAppendEquiv n (n + 1))).map sortDistinctTuple

/-- The unnormalized density of the ordered superposition in even- and odd-rank coordinates. -/
def goeSuperpositionWeight {n : ℕ} (z : Fin (n + (n + 1)) → ℝ) : ℝ :=
  (2 : ℝ) ^ n * ((∏ i, decimationGaussian (z i)) *
    (Matrix.vandermonde (evenRankSubtuple z)).det * (Matrix.vandermonde (oddRankSubtuple z)).det)

private theorem strictMono_comp_iff_of_strictMono {ι κ : Type*} [Preorder ι] [LinearOrder κ]
    {z : κ → ℝ} (hz : StrictMono z) (f : ι → κ) : StrictMono (z ∘ f) ↔ StrictMono f :=
  ⟨fun h _ _ hij => hz.lt_iff_lt.mp (h hij), fun h => hz.comp h⟩

/-- On the increasing chamber, summing the separate densities over permutations gives exactly
 the even/odd Vandermonde product. -/
theorem sum_orderedGoeDensities_eq_superpositionWeight {n : ℕ} {z : Fin (n+(n+1)) → ℝ}
    (hz : StrictMono z) :
    (∑ σ : Perm (Fin (n+(n+1))), orderedGoeDensity n (z ∘ σ.symm ∘ Fin.castAdd (n+1)) *
      orderedGoeDensity (n+1) (z ∘ σ.symm ∘ Fin.natAdd n)) = ENNReal.ofReal (goeSuperpositionWeight z) := by
  classical
  let m := n + 1
  let R := n + m
  let G : ℝ := ∏ i : Fin R, decimationGaussian (z i)
  let H (σ : Perm (Fin R)) : ℝ :=
    (Matrix.vandermonde (z ∘ σ ∘ Fin.castAdd m)).det * (Matrix.vandermonde (z ∘ σ ∘ Fin.natAdd n)).det
  have hG : 0 ≤ G := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hH (σ : IncreasingShuffle n m) : 0 ≤ H σ.val :=
    mul_nonneg (vandermonde_det_nonneg_of_monotone (hz.comp σ.property.1).monotone)
      (vandermonde_det_nonneg_of_monotone (hz.comp σ.property.2).monotone)
  have hterm (σ : Perm (Fin R)) : orderedGoeDensity n (z ∘ σ ∘ Fin.castAdd m) *
      orderedGoeDensity m (z ∘ σ ∘ Fin.natAdd n) =
      if IsIncreasingShuffle (m := n) (n := m) σ then ENNReal.ofReal (G * H σ) else 0 := by
    let L := z ∘ σ ∘ Fin.castAdd m
    let U := z ∘ σ ∘ Fin.natAdd n
    have hL : L ∈ Rigidity.chamber n ↔ StrictMono (σ ∘ Fin.castAdd m) :=
      strictMono_comp_iff_of_strictMono hz _
    have hU : U ∈ Rigidity.chamber m ↔ StrictMono (σ ∘ Fin.natAdd n) :=
      strictMono_comp_iff_of_strictMono hz _
    by_cases hl : L ∈ Rigidity.chamber n
    · by_cases hu : U ∈ Rigidity.chamber m
      · have hs : IsIncreasingShuffle (m := n) (n := m) σ := ⟨hL.mp hl, hU.mp hu⟩
        change orderedGoeDensity n L * orderedGoeDensity m U = _
        rw [orderedGoeDensity, orderedGoeDensity, indicator_of_mem hl, indicator_of_mem hu, ite_eq_left hs,
          goeOscillatorWeight_eq_vandermondeGaussians, goeOscillatorWeight_eq_vandermondeGaussians]
        have hL0 : 0 ≤ (∏ i, decimationGaussian (L i)) * (Matrix.vandermonde L).det :=
          mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
            (vandermonde_det_nonneg_of_monotone (show StrictMono L from hl).monotone)
        rw [← ENNReal.ofReal_mul hL0]
        have hprod := Equiv.prod_comp σ (fun i : Fin R => decimationGaussian (z i))
        rw [Fin.prod_univ_add] at hprod
        have hEq : (∏ i, decimationGaussian (L i)) * (∏ j, decimationGaussian (U j)) = G := hprod
        congr 1
        have hr : ((∏ i, decimationGaussian (L i)) * (Matrix.vandermonde L).det) *
            ((∏ j, decimationGaussian (U j)) * (Matrix.vandermonde U).det) =
            ((∏ i, decimationGaussian (L i)) * (∏ j, decimationGaussian (U j))) * H σ := by
          dsimp [H, L, U]
          ring
        rw [hr, hEq]
      · have hs : ¬IsIncreasingShuffle (m := n) (n := m) σ := fun h => hu (hU.mpr h.2)
        change orderedGoeDensity n L * orderedGoeDensity m U = _
        simp only [orderedGoeDensity, indicator_of_notMem hu, mul_zero, ite_eq_right hs]
    · have hs : ¬IsIncreasingShuffle (m := n) (n := m) σ := fun h => hl (hL.mpr h.1)
      change orderedGoeDensity n L * orderedGoeDensity m U = _
      simp only [orderedGoeDensity, indicator_of_notMem hl, zero_mul, ite_eq_right hs]
  have hsplit : (∑ σ : Perm (Fin R), if IsIncreasingShuffle (m := n) (n := m) σ then
      ENNReal.ofReal (G * H σ) else 0) = ∑ σ : IncreasingShuffle n m, ENNReal.ofReal (G * H σ.val) := by
    rw [← Finset.sum_filter]
    symm
    change (∑ σ : {σ : Perm (Fin R) // IsIncreasingShuffle (m := n) (n := m) σ},
      ENNReal.ofReal (G * H σ.val)) = _
    have huniv : (Finset.univ : Finset (Perm (Fin R))).subtype
        (IsIncreasingShuffle (m := n) (n := m)) = Finset.univ := by ext; simp
    rw [← huniv]
    exact Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := IsIncreasingShuffle (m := n) (n := m))
      (fun σ => ENNReal.ofReal (G * H σ))
  have hshuffle : (∑ σ : IncreasingShuffle n m, H σ.val) =
      (2 : ℝ) ^ n * (Matrix.vandermonde (evenRankSubtuple z)).det * (Matrix.vandermonde (oddRankSubtuple z)).det := by
    let e : IncreasingShuffle n m ≃ powersetCard (Fin R) n := increasingShuffleEquiv
    rw [← Equiv.sum_comp e.symm (fun σ : IncreasingShuffle n m => H σ.val)]
    have he (I : powersetCard (Fin R) n) : H (e.symm I).val =
        (Matrix.vandermonde (sortedSubtuple z I)).det * (Matrix.vandermonde (sortedSubtuple z
          (powersetCard.compl (by simp [R, m, Nat.add_comm] : m+n = Fintype.card (Fin R)) I))).det := by
      have hI : shuffleLeftSubset (e.symm I) = I := e.apply_symm_apply I
      have hL (i : Fin n) := ofFinEmbEquiv_symm_shuffleLeftSubset (e.symm I) i
      have hU (j : Fin m) := ofFinEmbEquiv_symm_shuffleLeftSubset_compl (e.symm I) j
      rw [hI] at hL hU
      have hL' : z ∘ (e.symm I).val ∘ Fin.castAdd m = sortedSubtuple z I := funext fun i => congrArg z (hL i).symm
      have hU' : z ∘ (e.symm I).val ∘ Fin.natAdd n = sortedSubtuple z _ := funext fun j => congrArg z (hU j).symm
      unfold H
      rw [hL', hU']
    simp_rw [he]
    exact sum_complement_vandermonde_eq_rank_products hz.monotone
  change (∑ σ : Perm (Fin R), orderedGoeDensity n (z ∘ σ.symm ∘ Fin.castAdd m) *
    orderedGoeDensity m (z ∘ σ.symm ∘ Fin.natAdd n)) = _
  rw [show (∑ σ : Perm (Fin R), orderedGoeDensity n (z ∘ σ.symm ∘ Fin.castAdd m) *
      orderedGoeDensity m (z ∘ σ.symm ∘ Fin.natAdd n)) =
      ∑ σ : Perm (Fin R), orderedGoeDensity n (z ∘ σ ∘ Fin.castAdd m) *
      orderedGoeDensity m (z ∘ σ ∘ Fin.natAdd n) from Equiv.sum_comp (Equiv.inv _)
        (fun σ : Perm (Fin R) => orderedGoeDensity n (z ∘ σ ∘ Fin.castAdd m) *
          orderedGoeDensity m (z ∘ σ ∘ Fin.natAdd n))]
  simp_rw [hterm]
  rw [hsplit, ← ENNReal.ofReal_sum_of_nonneg (fun σ _ => mul_nonneg hG (hH σ)), ← Finset.mul_sum, hshuffle]
  congr 1
  unfold goeSuperpositionWeight
  change G * _ = (2 : ℝ) ^ n * (G * _ * _)
  ring

instance orderedGoeSuperposition_probability (n : ℕ) : IsProbabilityMeasure (orderedGoeSuperposition n) := by
  unfold orderedGoeSuperposition
  have : IsProbabilityMeasure (((orderedGoeOscillatorLaw n).prod (orderedGoeOscillatorLaw (n+1))).map
      (tupleAppendEquiv n (n+1))) :=
    (Measure.isProbabilityMeasure_map_iff (tupleAppendEquiv n (n+1)).measurable.aemeasurable).2 inferInstance
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sortDistinctTuple _).aemeasurable).2 inferInstance

/-- Concatenating independent oscillator GOEs gives their product density in the two blocks. -/
theorem map_orderedGoeOscillatorLaws_tupleAppend {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ a b : ℝ≥0∞, ((orderedGoeOscillatorLaw m).prod (orderedGoeOscillatorLaw n)).map
      (tupleAppendEquiv m n) = volume.withDensity (fun x =>
        (a * orderedGoeDensity m (x ∘ Fin.castAdd n)) * (b * orderedGoeDensity n (x ∘ Fin.natAdd m))) := by
  obtain ⟨a, ha⟩ := orderedGoeOscillatorLaw_eq_smul_density hm
  obtain ⟨b, hb⟩ := orderedGoeOscillatorLaw_eq_smul_density hn
  let f := orderedGoeDensity m
  let g := orderedGoeDensity n
  have hf : Measurable f := measurable_orderedGoeDensity _
  have hg : Measurable g := measurable_orderedGoeDensity _
  have h₁ : orderedGoeOscillatorLaw m = volume.withDensity (a • f) := by rw [withDensity_smul _ hf]; exact ha
  have h₂ : orderedGoeOscillatorLaw n = volume.withDensity (b • g) := by rw [withDensity_smul _ hg]; exact hb
  have hf' : Measurable (a • f) := hf.const_mul _
  have hg' : Measurable (b • g) := hg.const_mul _
  exact ⟨a, b, by rw [h₁, h₂, map_tupleAppendEquiv_prod_withDensity hf' hg']; rfl⟩

/-- The ordered GOE superposition has its dimension-dependent scalar times the
explicit ordered density. -/
theorem orderedGoeSuperposition_eq_smul_density {n : ℕ} (hn : 0 < n) :
    ∃ c : ℝ≥0∞, orderedGoeSuperposition n = c •
      (volume.restrict (Rigidity.chamber (n+(n+1)))).withDensity (fun x => ENNReal.ofReal (goeSuperpositionWeight x)) := by
  obtain ⟨a, b, hAppend⟩ := map_orderedGoeOscillatorLaws_tupleAppend hn (Nat.succ_pos n)
  let f := orderedGoeDensity n
  let g := orderedGoeDensity (n+1)
  have hf : Measurable f := measurable_orderedGoeDensity _
  have hg : Measurable g := measurable_orderedGoeDensity _
  let R := n+(n+1)
  let F (x : Fin R → ℝ) := f (x ∘ Fin.castAdd (n+1)) * g (x ∘ Fin.natAdd n)
  let G (x : Fin R → ℝ) := (a • f) (x ∘ Fin.castAdd (n+1)) * (b • g) (x ∘ Fin.natAdd n)
  have hApp : ((orderedGoeOscillatorLaw n).prod (orderedGoeOscillatorLaw (n+1))).map
      (tupleAppendEquiv n (n+1)) = volume.withDensity G := hAppend
  have hf' : Measurable (a • f) := hf.const_mul _
  have hg' : Measurable (b • g) := hg.const_mul _
  have hF : Measurable F :=
    (hf.comp (Measurable.of_eval fun _ => measurable_pi_apply _)).mul
      (hg.comp (Measurable.of_eval fun _ => measurable_pi_apply _))
  have hG : Measurable G :=
    (hf'.comp (Measurable.of_eval fun _ => measurable_pi_apply _)).mul
      (hg'.comp (Measurable.of_eval fun _ => measurable_pi_apply _))
  have hnorm : (fun z : Fin R → ℝ => ∑ σ : Perm (Fin R), G (z ∘ σ.symm)) =
      (a * b) • (fun z : Fin R → ℝ => ∑ σ : Perm (Fin R), F (z ∘ σ.symm)) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [G, F, Pi.smul_apply, smul_eq_mul]
    ac_rfl
  have hmeas : Measurable (fun z : Fin R → ℝ => ∑ σ : Perm (Fin R), F (z ∘ σ.symm)) := by
    apply Finset.measurable_sum _
    intro σ _
    exact hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  refine ⟨a*b, ?_⟩
  rw [orderedGoeSuperposition, hApp, map_sortDistinctTuple_withDensity hG, hnorm, withDensity_smul _ hmeas]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (Rigidity.isOpen_chamber R).measurableSet] with z hz
  exact sum_orderedGoeDensities_eq_superpositionWeight hz

end LevyProbe
