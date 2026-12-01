module

public import Gaussian.GOEPfaffian
public import Mathlib.GroupTheory.Perm.Sign

/-! Normalization of the Pfaffian on the interlaced symplectic matrix. -/

@[expose] public section

noncomputable section

open Equiv Matrix
open scoped BigOperators

namespace LevyProbe

variable {k : ℕ}

/-- The standard symplectic matrix with the two members of each pair adjacent. -/
def goePairedSymplectic (k : ℕ) : Matrix (GOEPairedIndex k) (GOEPairedIndex k) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then
    if p.2 = q.2 then 0 else if p.2 = 0 then 1 else -1 else 0

private def swapWithinPair (a : Fin 2) : Perm (Fin 2) :=
  if a = 0 then 1 else Equiv.swap 0 1

private theorem swapWithinPair_zero (a : Fin 2) : swapWithinPair a 0 = a := by
  fin_cases a <;> simp [swapWithinPair]

private theorem swapWithinPair_one (a b : Fin 2) (hab : a ≠ b) : swapWithinPair a 1 = b := by
  fin_cases a <;> fin_cases b <;> simp_all [swapWithinPair]

private def permutePairs (α : Perm (Fin k)) : Perm (GOEPairedIndex k) :=
  Equiv.prodCongrLeft (fun _ : Fin 2 => α)

private def orientPairs (ε : Fin k → Fin 2) : Perm (GOEPairedIndex k) :=
  Equiv.prodCongrRight (fun i => swapWithinPair (ε i))

private def pairedPerm (α : Perm (Fin k)) (ε : Fin k → Fin 2) : Perm (GOEPairedIndex k) :=
  permutePairs α * orientPairs ε

private theorem pairedPerm_apply (α : Perm (Fin k)) (ε : Fin k → Fin 2) (i : Fin k) (j : Fin 2) :
    pairedPerm α ε (i, j) = (α i, swapWithinPair (ε i) j) := rfl

private def SupportsPairedSymplectic (σ : Perm (GOEPairedIndex k)) : Prop :=
  ∀ i : Fin k, (σ (i, 0)).1 = (σ (i, 1)).1 ∧ (σ (i, 0)).2 ≠ (σ (i, 1)).2

private theorem supports_pairedPerm (α : Perm (Fin k)) (ε : Fin k → Fin 2) :
    SupportsPairedSymplectic (pairedPerm α ε) := by
  intro i
  simp only [pairedPerm_apply]
  exact ⟨True.intro, fun h => Fin.zero_ne_one ((swapWithinPair (ε i)).injective h)⟩

private theorem pairedPerm_covers (σ : Perm (GOEPairedIndex k)) (hσ : SupportsPairedSymplectic σ) :
    ∃ (α : Perm (Fin k)) (ε : Fin k → Fin 2), pairedPerm α ε = σ := by
  let a (i : Fin k) := (σ (i, 0)).1
  let ε (i : Fin k) := (σ (i, 0)).2
  have hex (i : Fin k) : ∃ j : Fin 2, σ (i, j) = (a i, 0) := by
    by_cases h : ε i = 0
    · exact ⟨0, Prod.ext rfl h⟩
    · refine ⟨1, Prod.ext (hσ i).1.symm ?_⟩
      change (σ (i, 1)).2 = 0
      have hne := (hσ i).2
      have hε : (σ (i, 0)).2 ≠ 0 := h
      omega
  have ha : Function.Injective a := by
    intro i j h
    obtain ⟨u, hu⟩ := hex i
    obtain ⟨v, hv⟩ := hex j
    have he : σ (i, u) = σ (j, v) := by rw [hu, hv, h]
    exact congrArg Prod.fst (σ.injective he)
  let α := Equiv.ofBijective a (Finite.injective_iff_bijective.1 ha)
  refine ⟨α, ε, ?_⟩
  ext ⟨i, j⟩ : 1
  rw [pairedPerm_apply]
  fin_cases j
  · simp [swapWithinPair_zero, α, a, ε]
  · exact Prod.ext (hσ i).1 (swapWithinPair_one _ _ (hσ i).2)

private def supportedPairedPermEquiv (k : ℕ) :
    (Perm (Fin k) × (Fin k → Fin 2)) ≃
      {σ : Perm (GOEPairedIndex k) // SupportsPairedSymplectic σ} :=
  Equiv.ofBijective
    (fun d => ⟨pairedPerm d.1 d.2, supports_pairedPerm d.1 d.2⟩) (by
      constructor
      · intro d e h
        have he (i : Fin k) : (d.1 i, d.2 i) = (e.1 i, e.2 i) := by
          have h' := congrArg (fun σ : {σ : Perm (GOEPairedIndex k) //
            SupportsPairedSymplectic σ} => σ.1 (i, 0)) h
          simpa [pairedPerm_apply, swapWithinPair_zero] using h'
        exact Prod.ext (Equiv.ext fun i => congrArg Prod.fst (he i))
          (funext fun i => congrArg Prod.snd (he i))
      · rintro ⟨σ, hσ⟩
        obtain ⟨α, ε, he⟩ := pairedPerm_covers σ hσ
        exact ⟨(α, ε), Subtype.ext he⟩)

private def signedSymplecticTerm (σ : Perm (GOEPairedIndex k)) : ℝ :=
  ((σ.sign : ℤ) : ℝ) * ∏ i : Fin k, goePairedSymplectic k (σ (i, 0)) (σ (i, 1))

private theorem signedSymplecticTerm_pairedPerm (α : Perm (Fin k)) (ε : Fin k → Fin 2) :
    signedSymplecticTerm (pairedPerm α ε) = 1 := by
  have hbase : (permutePairs α).sign = 1 := by
    rw [permutePairs, Perm.sign_prodCongrLeft, Fin.prod_univ_two]
    exact Int.units_mul_self (α.sign)
  have hsign : (pairedPerm α ε).sign = ∏ i, (swapWithinPair (ε i)).sign := by
    rw [pairedPerm, map_mul, hbase, one_mul, orientPairs, Perm.sign_prodCongrRight]
  have hentry (i : Fin k) : goePairedSymplectic k (pairedPerm α ε (i, 0))
      (pairedPerm α ε (i, 1)) = (((swapWithinPair (ε i)).sign : ℤ) : ℝ) := by
    rw [pairedPerm_apply, pairedPerm_apply]
    generalize ε i = a
    fin_cases a <;> simp [goePairedSymplectic, swapWithinPair]
  unfold signedSymplecticTerm
  simp_rw [hentry]
  rw [hsign]
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  exact_mod_cast Int.units_coe_mul_self ((swapWithinPair (ε i)).sign)

private theorem signedSymplecticTerm_of_not_supports (σ : Perm (GOEPairedIndex k))
    (h : ¬SupportsPairedSymplectic σ) : signedSymplecticTerm σ = 0 := by
  unfold SupportsPairedSymplectic at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hz : goePairedSymplectic k (σ (i, 0)) (σ (i, 1)) = 0 := by
    by_cases he : (σ (i, 0)).1 = (σ (i, 1)).1
    · simp [goePairedSymplectic, he, hi he]
    · simp [goePairedSymplectic, he]
  have hp : (∏ j : Fin k, goePairedSymplectic k (σ (j, 0)) (σ (j, 1))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hz
  simp only [signedSymplecticTerm, hp, mul_zero]

/-- The normalized Pfaffian of the interlaced symplectic matrix is one. -/
theorem goePfaffian_pairedSymplectic (k : ℕ) : goePfaffian (goePairedSymplectic k) = 1 := by
  classical
  have hsum : (∑ σ : Perm (GOEPairedIndex k), signedSymplecticTerm σ) =
      (2 : ℝ) ^ k * (k.factorial : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ SupportsPairedSymplectic]
    have hzero :
        (∑ σ ∈ Finset.univ.filter (fun σ : Perm (GOEPairedIndex k) =>
          ¬SupportsPairedSymplectic σ), signedSymplecticTerm σ) = 0 :=
      Finset.sum_eq_zero fun σ hσ => signedSymplecticTerm_of_not_supports σ (Finset.mem_filter.mp hσ).2
    have hsub : (∑ σ : {σ : Perm (GOEPairedIndex k) // SupportsPairedSymplectic σ},
        signedSymplecticTerm σ.1) =
          ∑ σ ∈ Finset.univ.filter (SupportsPairedSymplectic (k := k)), signedSymplecticTerm σ := by
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
          (p := SupportsPairedSymplectic) signedSymplecticTerm)
    rw [hzero, add_zero, ← hsub]
    rw [← Equiv.sum_comp (supportedPairedPermEquiv k)]
    change (∑ d : Perm (Fin k) × (Fin k → Fin 2),
      signedSymplecticTerm (pairedPerm d.1 d.2)) = _
    simp [signedSymplecticTerm_pairedPerm, Fintype.card_perm, Nat.cast_pow, mul_comm]
  have hnormalizer : ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≠ 0 := by positivity
  change ((2 : ℝ) ^ k * (k.factorial : ℝ))⁻¹ *
    (∑ σ : Perm (GOEPairedIndex k), signedSymplecticTerm σ) = 1
  rw [hsum, inv_mul_cancel₀ hnormalizer]

end LevyProbe
