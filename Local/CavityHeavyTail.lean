module

public import Local.CavityTail
public import EntryLaw.QuadraticTruncation

/-! The manuscript's heavy-tailed Schur error estimate. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `sitisi`: the diagonal entry minus the ordered off-diagonal cavity term. -/
def singleSiteCavityError {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) : ℂ :=
  (symmetricFill x i i : ℂ) - offDiagonalCavity x i E η id

private theorem measureReal_abs_entry_ge {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (i j : Fin n) (s : ℝ) :
    (Measure.pi fun _ : UpperIndex n => μ).real {x | s ≤ |symmetricFill x i j|} =
      μ.real {y | s ≤ |y|} := by
  let k := rowUpperIndex i j
  have h := measurePreserving_eval (fun _ : UpperIndex n => μ) k
  have hSet : MeasurableSet {y : ℝ | s ≤ |y|} := measurableSet_le measurable_const (by fun_prop)
  change (Measure.pi fun _ : UpperIndex n => μ).real
    ((Function.eval k) ⁻¹' {y | s ≤ |y|}) = _
  rw [← map_measureReal_apply h.measurable hSet, h.map_eq]

private theorem cavity_variance_tail_arithmetic {n : ℕ} (hn : 0 < n)
    {t η α D : ℝ} (ht : 0 < t) (hη : 0 < η) :
    (2 * ((D / (n : ℝ)) * (Real.sqrt t)^(2-α))^2 * ((n : ℝ) / η^2)) /
        (t / (Real.sqrt n * η))^2 =
      2 * D^2 * t^(-α) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : (Real.sqrt t ^ (2-α)) ^ (2:ℕ) = t^(2-α) := by
    rw [← Real.rpow_mul_natCast (Real.sqrt_nonneg t), Real.sqrt_eq_rpow,
      ← Real.rpow_mul ht.le]
    congr 1
    norm_num
    ring
  have hd : (t / (Real.sqrt n * η))^2 = t^2 / ((n : ℝ) * η^2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hN.le]
  rw [mul_pow, hs, hd]
  have hp : t ^ (2-α) = t^(2:ℕ) * t^(-α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]
    norm_num
    congr 1
  rw [hp]
  field_simp

/-- `tiestimateprobability2`: an iid symmetric upper-entry law with the stated
tail gives the finite-size Schur error bound, uniformly over all real energies. -/
theorem measureReal_singleSiteCavityError_heavy_tail {α C₀ η₀ : ℝ}
    (hα : α ∈ Ioo 0 2) (hC₀ : 0 < C₀) (hη₀ : 0 < η₀) :
    ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ μ : Measure ℝ, ∀ [IsProbabilityMeasure μ],
      μ.map Neg.neg = μ →
      (∀ u : ℝ, 0 < u → μ.real {y | u ≤ |y|} ≤ C₀ / ((n : ℝ)*u^α+1)) →
      ∀ (i : Fin n) (E η t : ℝ), 0 < η → η ≤ η₀ → 1 ≤ t →
      (Measure.pi fun _ : UpperIndex n => μ).real
        {x | C * t / (Real.sqrt n * η) ≤ ‖singleSiteCavityError x i E η‖} ≤ C * t^(-α/2) := by
  let D := C₀ / (1-α/2)
  have hD : 0 < D := div_pos hC₀ (by linarith [hα.2])
  let C := 2 + 2*D^2 + C₀ + C₀*η₀^α
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n hn μ hprob hSym hTail i E η t hη hηmax ht
  let P := Measure.pi fun _ : UpperIndex n => μ
  let J := {j : Fin n // j ≠ i}
  let s := Real.sqrt t
  let d := t / (Real.sqrt n * η)
  let V := (D / (n : ℝ)) * s^(2-α)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hs : 0 < s := Real.sqrt_pos.mpr ht₀
  have hd : 0 < d := div_pos ht₀ (mul_pos (Real.sqrt_pos.mpr hN) hη)
  obtain ⟨_, h₁, h₀, h₂, h₂V⟩ :=
    smallPart_map_centered_moments hα hC₀ hs hn μ hSym hTail
  let A := {x : UpperEntries n | d ≤ ‖offDiagonalCavity x i E η (smallPart s)‖}
  let B (j : J) := {x : UpperEntries n | s ≤ |symmetricFill x i j|}
  let M := {x : UpperEntries n | d ≤ |symmetricFill x i i|}
  have hA : P.real A ≤ 2*D^2*t^(-α) := by
    refine (measureReal_offDiagonalCavity_tail_of_map i E η hη μ (smallPart s)
      (measurable_smallPart_entryLaw s) (show 0 ≤ V from by dsimp [V]; positivity)
      hd h₀ h₁ h₂ h₂V).trans_eq ?_
    exact cavity_variance_tail_arithmetic hn ht₀ hη
  have hB (j : J) : P.real (B j) ≤ C₀ / ((n : ℝ)*s^α) := by
    rw [measureReal_abs_entry_ge]
    exact (hTail s hs).trans (div_le_div_of_nonneg_left hC₀.le
      (mul_pos hN (Real.rpow_pos_of_pos hs _)) (by linarith))
  have hUnion : P.real (⋃ j, B j) ≤ C₀ * t^(-α/2) := by
    have hcard : Fintype.card J ≤ n :=
      (Fintype.card_le_of_injective (Subtype.val : J → Fin n) Subtype.val_injective).trans_eq
        (Fintype.card_fin n)
    calc
      _ ≤ ∑ j, P.real (B j) := measureReal_iUnion_fintype_le B
      _ ≤ ∑ _j : J, C₀ / ((n : ℝ)*s^α) := Finset.sum_le_sum fun j _ => hB j
      _ = (Fintype.card J : ℝ) * (C₀ / ((n : ℝ)*s^α)) := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (C₀ / ((n : ℝ)*s^α)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = C₀ * t^(-α/2) := by
        have hpow : s^α = t^(α/2) := by
          dsimp [s]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht₀.le]
          congr 1
          ring
        rw [hpow, show -α/2 = -(α/2) by ring, Real.rpow_neg ht₀.le]
        field_simp
  have hM : P.real M ≤ C₀ * η₀^α * t^(-α/2) := by
    rw [measureReal_abs_entry_ge]
    exact measureReal_diagonal_entry_threshold_le hα hC₀ hη hηmax ht hn μ hTail
  have hC₂ : 2 ≤ C := by
    dsimp [C]
    linarith only [sq_nonneg D, hC₀.le, mul_nonneg hC₀.le (Real.rpow_nonneg hη₀.le α)]
  change P.real {x | C * t / (Real.sqrt n * η) ≤ ‖singleSiteCavityError x i E η‖} ≤ _
  have hSub : {x : UpperEntries n | C * t / (Real.sqrt n * η) ≤ ‖singleSiteCavityError x i E η‖} ⊆
      (A ∪ (⋃ j, B j)) ∪ M := by
    intro x hx
    by_contra hx'
    have hA' : x ∉ A := fun h => hx' (Or.inl (Or.inl h))
    have hRow (j : J) : |symmetricFill x i j| < s :=
      lt_of_not_ge fun h => hx' (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩)))
    have hM' : |symmetricFill x i i| < d := lt_of_not_ge fun h => hx' (Or.inr h)
    have hEq : offDiagonalCavity x i E η id = offDiagonalCavity x i E η (smallPart s) := by
      unfold offDiagonalCavity
      congr 1
      funext j
      simp [smallPart, hRow j]
    have hQ : ‖offDiagonalCavity x i E η (smallPart s)‖ < d := lt_of_not_ge hA'
    have hErr : ‖singleSiteCavityError x i E η‖ < 2*d := by
      unfold singleSiteCavityError
      rw [hEq]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hBound : 2*d ≤ C*t / (Real.sqrt n * η) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hC₂ hd.le
    exact (not_lt_of_ge hx) (hErr.trans_le hBound)
  have hPow : t^(-α) ≤ t^(-α/2) :=
    Real.rpow_le_rpow_of_exponent_le ht (by linarith [hα.1])
  calc
    _ ≤ P.real ((A ∪ (⋃ j, B j)) ∪ M) := measureReal_mono hSub
    _ ≤ (P.real A + P.real (⋃ j, B j)) + P.real M :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ (2*D^2*t^(-α) + C₀*t^(-α/2)) + C₀*η₀^α*t^(-α/2) :=
      add_le_add (add_le_add hA hUnion) hM
    _ ≤ (2*D^2*t^(-α/2) + C₀*t^(-α/2)) + C₀*η₀^α*t^(-α/2) := by gcongr
    _ ≤ _ := by
      dsimp [C]
      nlinarith only [Real.rpow_nonneg ht₀.le (-α/2)]


/-- `alphatiestimate`: the original estimate applied to the actual removal law. -/
theorem measureReal_removed_singleSiteCavityError_heavy_tail {α η₀ : ℝ}
    (hα : α ∈ Ioo 0 2) (hη₀ : 0 < η₀) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ (i : Fin n) (E η t : ℝ), 0 < η → η ≤ η₀ → 1 ≤ t →
      (removedLawAtCutoff p law n).real
        {x | C * t / (Real.sqrt n * η) ≤ ‖singleSiteCavityError x i E η‖} ≤ C * t^(-α/2) := by
  obtain ⟨C₀, hC₀, hMarginal⟩ := removedEntryMarginal_symm_and_tail hα.1 p law
  obtain ⟨C, hC, h⟩ := measureReal_singleSiteCavityError_heavy_tail hα hC₀ hη₀
  refine ⟨C, hC, fun n hn i E η t hη hηmax ht => ?_⟩
  let f := middlePart ((n : ℝ)^(-p.ν))
  let μ := (scaledEntryLaw law n).map f
  have hf : Measurable f := by
    unfold f middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  obtain ⟨hSym, hTail⟩ := hMarginal n hn
  rw [removedLawAtCutoff_eq_pi_map]
  exact h n hn μ hSym hTail i E η t hη hηmax ht

/-- `sitisi`: the diagonal part of the single-site quadratic form. -/
def diagonalCavitySum {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) : ℂ :=
  ∑ j : {a : Fin n // a ≠ i}, ((symmetricFill x i j)^2 : ℝ) • minorResolvent x i E η j j

private theorem sum_minor_split_diagonal {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) :
    (∑ j : {a : Fin n // a ≠ i}, ∑ k : {a : Fin n // a ≠ i},
      complexifiedMatrix x i j * minorResolvent x i E η j k * complexifiedMatrix x k i) =
      diagonalCavitySum x i E η + offDiagonalCavity x i E η id := by
  let J := {a : Fin n // a ≠ i}
  let v (j : J) := symmetricFill x i j
  have hsym (j : Fin n) : symmetricFill x j i = symmetricFill x i j := by
    simp [symmetricFill, min_comm, max_comm]
  have hterm (j k : J) : complexifiedMatrix x i j * minorResolvent x i E η j k *
      complexifiedMatrix x k i = (v j*v k) • minorResolvent x i E η j k := by
    change (↑(symmetricFill x i j) : ℂ) * minorResolvent x i E η j k *
      (↑(symmetricFill x k i) : ℂ) = _
    rw [hsym k.val]
    simp only [v, Complex.real_smul, Complex.ofReal_mul]
    ring
  simp_rw [hterm]
  exact sum_quadratic_eq_diagonal_add_offDiagonal (minorResolvent x i E η) v


/-- `gii1`: the diagonal resolvent is the reciprocal of the exact manuscript cavity denominator. -/
theorem diagonalResolvent_eq_cavity_reciprocal {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : η ≠ 0) :
    diagonalResolvent x i E η =
      (singleSiteCavityError x i E η - ((E : ℂ) + (η : ℂ) * Complex.I) -
        diagonalCavitySum x i E η)⁻¹ := by
  have h := inv_diagonalResolvent_eq_sum_minor x i E η hη
  rw [sum_minor_split_diagonal] at h
  have he : (diagonalResolvent x i E η)⁻¹ =
      singleSiteCavityError x i E η - ((E : ℂ) + (η : ℂ) * Complex.I) -
        diagonalCavitySum x i E η := by
    rw [h]
    change (↑(symmetricFill x i i) : ℂ) - _ - (_ + _) = _
    unfold singleSiteCavityError
    ring
  rw [← he, inv_inv]

end LevyProbe
