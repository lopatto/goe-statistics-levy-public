module

public import Gaussian.GOERigidityAdapter
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.SubGaussian.Basic

/-! Uniform polynomial initial support of the actual Gaussian and GOE spectra. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- A single upper-coordinate supremum bounds the whole ordered spectrum. -/
theorem norm_ascendingGOEEigenvalue_le_card_mul_norm {n : ℕ} (x : UpperEntries n) :
    ‖ascendingGOEEigenvalue x‖ ≤ (n:ℝ)*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  let A := symmetricFill x
  let hA := symmetricFill_isHermitian x
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let k : Fin n := e (Fin.cast (Fintype.card_fin n).symm j.rev)
  have hVal : hA.eigenvalues k = ascendingGOEEigenvalue x j := by
    change hA.eigenvalues₀ (e.symm (e (Fin.cast (Fintype.card_fin n).symm j.rev))) =
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j.rev)
    rw [Equiv.symm_apply_apply]
  have hEigen : Module.End.HasEigenvalue A.toLin' (ascendingGOEEigenvalue x j) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum,Matrix.spectrum_toLin',← hVal]
    exact hA.eigenvalues_mem_spectrum_real k
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball hEigen
  have hRow (k : Fin n) : ‖A i k‖ ≤ ‖x‖ :=
    norm_le_pi_norm x (⟨(min i k,max i k),min_le_max⟩ : UpperIndex n)
  have hNear : ‖ascendingGOEEigenvalue x j-A i i‖ ≤
      ∑ k ∈ Finset.univ.erase i, ‖A i k‖ := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hi
  calc
    _ ≤ ‖ascendingGOEEigenvalue x j-A i i‖+‖A i i‖ := by
      simpa only [sub_add_cancel] using norm_add_le (ascendingGOEEigenvalue x j-A i i) (A i i)
    _ ≤ (∑ k ∈ Finset.univ.erase i, ‖A i k‖)+‖A i i‖ := add_le_add hNear le_rfl
    _ = ∑ k : Fin n, ‖A i k‖ := Finset.sum_erase_add _ _ (Finset.mem_univ i)
    _ ≤ ∑ _k : Fin n, ‖x‖ := Finset.sum_le_sum fun k _ => hRow k
    _ = _ := by simp [nsmul_eq_mul]

/-- The Gaussian coordinate supremum has an explicit exponentially small
tail once the matrix size is at least two. -/
theorem measureReal_goe_norm_excess_le {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    (goe n).real {x | u < ‖x‖} ≤ 2*(n:ℝ)^2*Real.exp (-(u^2/2)) := by
  let v (q : UpperIndex n) : ℝ≥0 :=
    ⟨(if q.val.1 = q.val.2 then 2 else 1)/(n:ℝ),by positivity⟩
  have hP : goe n = Measure.pi fun q => gaussianReal 0 (v q) := rfl
  have hLaw (q : UpperIndex n) : HasLaw (fun x : UpperEntries n => x q) (gaussianReal 0 (v q)) (goe n) := by
    rw [hP]
    exact (measurePreserving_eval (fun q => gaussianReal 0 (v q)) q).hasLaw
  have hV (q : UpperIndex n) : v q ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    change (if q.val.1 = q.val.2 then 2 else 1)/(n:ℝ) ≤ 1
    have hN : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    apply (div_le_one (zero_lt_two.trans_le hN)).2
    split_ifs
    · exact hN
    · linarith
  let bad (q : UpperIndex n) : Set (UpperEntries n) := {x | u < |x q|}
  have hTail (q : UpperIndex n) : (goe n).real (bad q) ≤ 2*Real.exp (-(u^2/2)) := by
    have hSub := (hLaw q).hasSubgaussianMGF.mono (hV q)
    have hIncl : bad q ⊆ {x : UpperEntries n | u ≤ x q} ∪ {x | u ≤ -x q} := by
      intro x hx
      change u < |x q| at hx
      rw [lt_abs] at hx
      exact hx.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)
    calc
      _ ≤ (goe n).real ({x : UpperEntries n | u ≤ x q} ∪ {x | u ≤ -x q}) := measureReal_mono hIncl
      _ ≤ (goe n).real {x : UpperEntries n | u ≤ x q} + (goe n).real {x | u ≤ -x q} := measureReal_union_le _ _
      _ ≤ 2*Real.exp (-(u^2/2)) := by
        have h := add_le_add (hSub.measure_ge_le hu) (hSub.neg.measure_ge_le hu)
        simpa only [NNReal.coe_one,mul_one,two_mul,Pi.neg_apply,neg_div] using h
  have hSub : {x : UpperEntries n | u < ‖x‖} ⊆ ⋃ q, bad q := by
    intro x hx
    by_contra hBad
    have h : ‖x‖ ≤ u := (pi_norm_le_iff_of_nonneg hu).2 (fun q => by
      rw [Real.norm_eq_abs]
      exact le_of_not_gt fun h => hBad (mem_iUnion.2 ⟨q,h⟩))
    exact (not_lt_of_ge h) hx
  have hCard : Fintype.card (UpperIndex n) ≤ n^2 := by
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
      Fintype.card_le_of_injective (Subtype.val : UpperIndex n → Fin n × Fin n) Subtype.val_injective
  calc
    _ ≤ (goe n).real (⋃ q, bad q) := measureReal_mono hSub
    _ ≤ ∑ q, (goe n).real (bad q) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _q : UpperIndex n, 2*Real.exp (-(u^2/2)) := Finset.sum_le_sum fun q _ => hTail q
    _ = (Fintype.card (UpperIndex n):ℝ)*(2*Real.exp (-(u^2/2))) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard : (Fintype.card (UpperIndex n):ℝ) ≤ (n:ℝ)^2)
        (by positivity : 0 ≤ 2*Real.exp (-(u^2/2)))
      linarith only [h]

end LevyProbe
