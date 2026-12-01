module

public import Gaussian.GOERigidityAdapter
import Mathlib.Order.Interval.Finset.Fin

/-! Counting functions, classical locations, and the finite-rank step of
LSY v4 Theorem 2.7. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The empirical distribution function of a finite enumerated spectrum. -/
def empiricalSpectralCDF {n : ℕ} (v : Fin n → ℝ) (E : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i => v i ≤ E).card : ℝ)/(n : ℝ)

theorem empiricalSpectralCDF_mono {n : ℕ} (v : Fin n → ℝ) :
    Monotone (empiricalSpectralCDF v) := by
  classical
  intro E E' h
  unfold empiricalSpectralCDF
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun i => v i ≤ E) ⊆
      Finset.univ.filter (fun i => v i ≤ E') := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans h⟩
  exact_mod_cast Finset.card_le_card hsub

/-- If the particle of zero-based rank `i` is at or below `E`, every particle
up to and including that rank contributes to the empirical CDF. -/
theorem rank_add_one_div_le_empiricalSpectralCDF {n : ℕ} {v : Fin n → ℝ}
    (hv : Monotone v) (i : Fin n) {E : ℝ} (hi : v i ≤ E) :
    ((i : ℝ)+1)/(n : ℝ) ≤ empiricalSpectralCDF v E := by
  classical
  have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j => v j ≤ E) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hv (Finset.mem_Iic.mp hj)).trans hi⟩
  have hc := Finset.card_le_card hsub
  rw [Fin.card_Iic] at hc
  unfold empiricalSpectralCDF
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

/-- If the particle of rank `i` lies above `E`, only the preceding ranks can
contribute to the empirical CDF. -/
theorem empiricalSpectralCDF_le_rank_div {n : ℕ} {v : Fin n → ℝ}
    (hv : Monotone v) (i : Fin n) {E : ℝ} (hi : E < v i) :
    empiricalSpectralCDF v E ≤ (i : ℝ)/(n : ℝ) := by
  classical
  have hsub : Finset.univ.filter (fun j => v j ≤ E) ⊆ Finset.Iio i := by
    intro j hj
    refine Finset.mem_Iio.mpr (lt_of_not_ge fun h => ?_)
    exact (not_lt_of_ge ((hv h).trans (Finset.mem_filter.mp hj).2)) hi
  have hc := Finset.card_le_card hsub
  rw [Fin.card_Iio] at hc
  unfold empiricalSpectralCDF
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

/-- The classical quantile defined by the CDF threshold in LSY v4
(2.28)–(2.29). -/
def classicalSpectralLocation (F : ℝ → ℝ) (p : ℝ) : ℝ :=
  sInf {E : ℝ | p ≤ F E}

/-- The rank cell contains both the upper-endpoint and half-step conventions
of LSY v4 (2.28)–(2.29) in zero-based ascending indexing. -/
theorem classicalSpectralRank_mem_cell {n : ℕ} (i : Fin n) (offset : ℝ)
    (h₀ : 0 ≤ offset) (h₁ : offset ≤ 1) :
    ((i : ℝ)+offset)/(n : ℝ) ∈ Icc ((i : ℝ)/(n : ℝ)) (((i : ℝ)+1)/(n : ℝ)) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  exact ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right h₀) hn,
    div_le_div_of_nonneg_right (add_le_add_right h₁ _) hn⟩

/-- A continuous monotone distribution function attains its prescribed
interior mass at its classical quantile. -/
theorem cdf_classicalSpectralLocation {F : ℝ → ℝ} (hF : Continuous F) (hmono : Monotone F)
    {p a b : ℝ} (ha : F a < p) (hb : p ≤ F b) :
    F (classicalSpectralLocation F p) = p := by
  let S : Set ℝ := {E | p ≤ F E}
  have hS : BddBelow S := by
    refine ⟨a, fun E hE => ?_⟩
    by_contra! h
    exact (not_le_of_gt ha) (hE.trans (hmono h.le))
  have hSne : S.Nonempty := ⟨b, hb⟩
  have hclosed : IsClosed S := isClosed_le continuous_const hF
  have hInf : sInf S ∈ S := hclosed.csInf_mem hSne hS
  have hab : a ≤ b := le_of_not_gt fun h => (not_le_of_gt ha) (hb.trans (hmono h.le))
  obtain ⟨β, _, hβ⟩ := intermediate_value_Icc hab hF.continuousOn
    (show p ∈ Icc (F a) (F b) from ⟨ha.le, hb⟩)
  have hβS : β ∈ S := hβ.ge
  exact le_antisymm ((hmono (csInf_le hS hβS)).trans hβ.le) hInf

/-- The finite-rank step of LSY v4 Theorem 2.7. A CDF approximation together
with a positive local mass margin at a classical quantile brackets the
eigenvalue of the same rank. Both rank offsets (2.28)–(2.29) are allowed. -/
theorem abs_eigenvalue_sub_classicalLocation_le_of_cdf {n : ℕ} {v : Fin n → ℝ}
    (hv : Monotone v) (i : Fin n) (F : ℝ → ℝ) {p r a : ℝ}
    (hp : p ∈ Icc ((i : ℝ)/(n : ℝ)) (((i : ℝ)+1)/(n : ℝ)))
    (hleft : F (classicalSpectralLocation F p-r)+a < p)
    (hright : p+a < F (classicalSpectralLocation F p+r))
    (hL : |empiricalSpectralCDF v (classicalSpectralLocation F p-r) -
      F (classicalSpectralLocation F p-r)| ≤ a)
    (hR : |empiricalSpectralCDF v (classicalSpectralLocation F p+r) -
      F (classicalSpectralLocation F p+r)| ≤ a) :
    |v i-classicalSpectralLocation F p| ≤ r := by
  let γ := classicalSpectralLocation F p
  have h₁ : γ-r < v i := by
    by_contra! h
    have hcount := rank_add_one_div_le_empiricalSpectralCDF hv i h
    linarith [(abs_le.mp hL).2, hp.2]
  have h₂ : v i ≤ γ+r := by
    by_contra! h
    have hcount := empiricalSpectralCDF_le_rank_div hv i h
    linarith [(abs_le.mp hR).1, hp.1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The manuscript's ascending enumeration supplies the monotonicity needed
by the finite-rank quantile argument for any real symmetric matrix. -/
theorem ascendingGOEEigenvalue_mono {n : ℕ} (x : UpperEntries n) :
    Monotone (ascendingGOEEigenvalue x) := by
  rw [← eigVec_ofPair_real_eq_ascendingGOEEigenvalue]
  exact Rigidity.eigAsc_monotone (Rigidity.Herm.isHermitian (Rigidity.Herm.ofPair x))

end LevyProbe
