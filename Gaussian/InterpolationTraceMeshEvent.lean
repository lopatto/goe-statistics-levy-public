module

public import Gaussian.InterpolationTraceMeshTransfer

/-! One finite union transfers trace estimates to the entire time-label rectangle. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- Finite node failures, common starting bounds, and the common time
modulus control the actual trace at all time-label pairs. -/
theorem measureReal_interpolationTraceMesh_bad_le
    {n M L : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Ω → ℝ → ℝ → Fin n → ℝ} {m : Ω → ℝ → ℝ → ℂ → ℂ}
    {J J' : ℝ → Set ℝ} {I : Set ℝ} (hI : ∀ η ∈ I, 0 < η)
    {T Δt Δa Ct Ca D : ℝ} (hCt : 0 ≤ Ct) (hCa : 0 ≤ Ca)
    (s : Fin M → ℝ) (a : Fin L → ℝ)
    (hNodes : ∀ j, s j ∈ Icc (0 : ℝ) T)
    (hTime : ∀ t ∈ Icc (0 : ℝ) T, ∃ j, t ∈ Icc (s j) (s j+Δt))
    (hLabel : ∀ α ∈ Icc (0 : ℝ) 1, ∃ k, |α-a k| ≤ Δa ∧ J α ⊆ J' (a k))
    (good : Set Ω) {εStart εT εNode : ℝ} (hStart : P.real goodᶜ ≤ εStart)
    (hMotion : P.real {ω | ∃ j : Fin M, ∃ α ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (s j) (s j+Δt),
      ∃ i : Fin n, Ct < |x ω α t i-x ω α (s j) i|} ≤ εT)
    (hAffine : ∀ ω ∈ good, ∀ α ∈ Icc (0 : ℝ) 1, ∀ k : Fin L, |α-a k| ≤ Δa →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin n, |x ω (a k) t i-x ω α t i| ≤ Ca)
    (hRef : ∀ ω ∈ good, ∀ α ∈ Icc (0 : ℝ) 1, ∀ k : Fin L, |α-a k| ≤ Δa →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin M, t ∈ Icc (s j) (s j+Δt) →
      ∀ E ∈ J α, ∀ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
      ‖m ω (a k) (s j) z-m ω α t z‖ ≤ (Δt/η+D*Δa)/η^2)
    (R : ℝ → ℝ)
    (hNode : ∀ (j : Fin M) (k : Fin L), P.real {ω | ∃ E ∈ J' (a k), ∃ η ∈ I,
      let z := (E : ℂ)+(η : ℂ)*Complex.I
      R η < ‖stieltjesVector (x ω (a k) (s j)) z-m ω (a k) (s j) z‖} ≤ εNode) :
    P.real {ω | ∃ α ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) T, ∃ E ∈ J α, ∃ η ∈ I,
      let z := (E : ℂ)+(η : ℂ)*Complex.I
      R η+(Ct+Ca+Δt/η+D*Δa)/η^2 < ‖stieltjesVector (x ω α t) z-m ω α t z‖} ≤
      εStart+εT+((M : ℝ)*(L : ℝ))*εNode := by
  let motion := {ω | ∃ j : Fin M, ∃ α ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (s j) (s j+Δt),
      ∃ i : Fin n, Ct < |x ω α t i-x ω α (s j) i|}
  let node := fun (p : Fin M × Fin L) => {ω | ∃ E ∈ J' (a p.2), ∃ η ∈ I,
      let z := (E : ℂ)+(η : ℂ)*Complex.I
      R η < ‖stieltjesVector (x ω (a p.2) (s p.1)) z-m ω (a p.2) (s p.1) z‖}
  refine (measureReal_mono (s₂ := (goodᶜ ∪ motion) ∪ (⋃ p, node p)) ?_).trans ?_
  · rintro ω ⟨α,hα,t,ht,E,hE,η,hη,hFail⟩
    by_contra hGood
    have hStart : ω ∈ good := by
      by_contra h
      exact hGood (Or.inl (Or.inl h))
    obtain ⟨j,hj⟩ := hTime t ht
    obtain ⟨k,hk,hJ⟩ := hLabel α hα
    let z := (E : ℂ)+(η : ℂ)*Complex.I
    have hz : z.im = η := by simp [z,Complex.mul_im]
    have hPos : 0 < z.im := hz ▸ hI η hη
    have hTimeBound (i : Fin n) : |x ω α t i-x ω α (s j) i| ≤ Ct := le_of_not_gt fun h =>
      hGood (Or.inl (Or.inr ⟨j,α,hα,t,hj,i,h⟩))
    have hCoordinates (i : Fin n) : |x ω (a k) (s j) i-x ω α t i| ≤ Ct+Ca := by
      have hTimeAtNode : |x ω α (s j) i-x ω α t i| ≤ Ct := by
        rw [abs_sub_comm]
        exact hTimeBound i
      exact ((abs_sub_le _ (x ω α (s j) i) _).trans
        (add_le_add (hAffine ω hStart α hα k hk (s j) (hNodes j) i) hTimeAtNode)).trans_eq (add_comm _ _)
    have hNodeBound : ‖stieltjesVector (x ω (a k) (s j)) z-m ω (a k) (s j) z‖ ≤ R η :=
      le_of_not_gt fun h => hGood (Or.inr (mem_iUnion.mpr ⟨(j,k),E,hJ hE,η,hη,h⟩))
    have hReference := hRef ω hStart α hα k hk t ht j hj E hE η hη
    change ‖m ω (a k) (s j) z-m ω α t z‖ ≤ (Δt/η+D*Δa)/η^2 at hReference
    rw [← hz] at hReference
    have h := norm_interpolationTraceDeviation_le_of_mesh hn hPos (add_nonneg hCt hCa)
      hCoordinates hNodeBound hReference
    rw [hz] at h
    exact (not_lt_of_ge h) hFail
  · refine (measureReal_union_le _ _).trans ?_
    have hGood := (measureReal_union_le goodᶜ motion).trans (add_le_add hStart hMotion)
    refine add_le_add hGood ((measureReal_iUnion_fintype_le node).trans ?_)
    calc
      _ ≤ ∑ _p : Fin M × Fin L, εNode := Finset.sum_le_sum (fun p _ => hNode p.1 p.2)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_mul]

end LevyProbe
