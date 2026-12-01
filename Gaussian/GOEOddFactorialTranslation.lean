module

public import Gaussian.GOEOddFiniteKernelIdentity
public import Gaussian.GOEEvenFactorialTranslation
import Gaussian.GOEHermiteOddUnfoldedTranslation
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-! Quantitative simultaneous translation of actual finite GOE factorial
tests, uniformly across both matrix-size parities. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- The positive unfolded even GOE factorial density is the nonnegative
square root of the balanced even kernel determinant. -/
theorem goeUnfoldedAtomDensity_eq_sqrt_evenKernel {n k : ℕ} (hn : 0 < n) (he : Even n)
    (a : Fin k → ℝ) : goeUnfoldedAtomDensity n k a = Real.sqrt (goeHermiteUnfoldedDet n a) := by
  obtain ⟨m, hm⟩ := he
  have hEq : n = m * 2 := by omega
  have hm' : 0 < m := by omega
  have hSquare : (goeUnfoldedAtomDensity n k a) ^ 2 = goeHermiteUnfoldedDet n a := by
    rw [goeUnfoldedAtomDensity, goeHermiteUnfoldedDet, det_goeHermiteUnfoldedKernel hn,
      mul_pow, ← pow_mul, Nat.mul_comm k 2]
    rw [hEq]
    exact congrArg (fun z => goeHermiteMicroscopicScale (m * 2) ^ (2 * k) * z)
      (sq_goeAtomPartitionCoefficient_eq_rawKernel hm' (goeHermiteMicroscopicScale (m * 2) • a))
  rw [← hSquare, Real.sqrt_sq (goeUnfoldedAtomDensity_nonneg hn a)]

private theorem exists_norm_evenGOE_factorialTest_translate_sub_le_continuous {k : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {n : ℕ}, 0 < n → Even n → ∀ {a b : ℝ}, a ≤ b →
      ∀ F : (Fin k → ℝ) → ℝ, Continuous F → HasCompactSupport F →
      (∀ v ∈ tsupport F, (∀ i j : Fin k, |v i - v j| ≤ L) ∧
        ∀ i t, t ∈ Icc a b → |goeHermiteMicroscopicScale n * (v i + t)| ≤ 1 / 2) →
      ‖factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - b)) -
        factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - a))‖ ≤
        Real.sqrt (C * ((Real.sqrt n)⁻¹ + (b - a) / n)) * ∫ v, ‖F v‖ := by
  obtain ⟨C, hC, hTranslate⟩ := exists_abs_sqrt_goeHermiteUnfoldedDet_translate_sub_le k hL
  refine ⟨C, hC, fun {n} hn hp {a b} hab F hF hCompact hGeometry => ?_⟩
  apply norm_factorialTest_goe_translate_sub_le_of_unfoldedAtom hn hF hCompact
  intro v hv
  rw [goeUnfoldedAtomDensity_eq_sqrt_evenKernel hn hp, goeUnfoldedAtomDensity_eq_sqrt_evenKernel hn hp,
    Real.norm_eq_abs]
  exact hTranslate hn v hab (hGeometry v hv).1 (hGeometry v hv).2

/-- `universalityperturbation2`: simultaneous translation within the central
oscillator strip changes the odd GOE factorial test by the same square-root
kernel bound as at even sizes. -/
theorem exists_norm_oddGOE_factorialTest_translate_sub_le_continuous (k : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {p : ℕ}, Even p → ∀ {a b : ℝ}, a ≤ b →
      ∀ F : (Fin k → ℝ) → ℝ, Continuous F → HasCompactSupport F →
      (∀ v ∈ tsupport F, (∀ i j : Fin k, |v i - v j| ≤ L) ∧
        ∀ i t, t ∈ Icc a b → |goeHermiteMicroscopicScale (p + 1) * (v i + t)| ≤ 1 / 2) →
      ‖factorialTest (goe (p + 1)) 0 (semicircleDensity 0) (fun v => F (fun i => v i - b)) -
        factorialTest (goe (p + 1)) 0 (semicircleDensity 0) (fun v => F (fun i => v i - a))‖ ≤
        Real.sqrt (C * ((Real.sqrt (p + 1 : ℕ))⁻¹ + (b - a) / (p + 1 : ℕ))) * ∫ v, ‖F v‖ := by
  obtain ⟨K, hK, hEntry⟩ := exists_norm_goeOddHermiteUnfoldedKernel_translate_sub_le
  obtain ⟨B, hB, hEnvelope⟩ := exists_norm_goeOddHermiteUnfoldedKernel_le
  let ι := Fin k × Fin 2
  let m := Fintype.card ι
  let M := max 1 (B * (1 + L))
  let A := M ^ m * (m.factorial : ℝ) * (m : ℝ)
  have hM : 1 ≤ M := le_max_left _ _
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * ((1 + L) * K), by positivity, fun {p} hp {a b} hab F hF hCompact hGeometry => ?_⟩
  apply norm_factorialTest_goe_translate_sub_le_of_unfoldedAtom (Nat.succ_pos p) hF hCompact
  intro v hv
  obtain ⟨hDiff, hStrip⟩ := hGeometry v hv
  let R := (Real.sqrt (p + 1 : ℕ))⁻¹ + (b - a) / (p + 1 : ℕ)
  let G (t : ℝ) : Matrix ι ι ℝ := Matrix.of fun i j =>
    goeOddHermiteUnfoldedKernel p (v i.1 + t) (v j.1 + t) i.2 j.2
  have hR : 0 ≤ R := by
    unfold R
    have := sub_nonneg.mpr hab
    positivity
  have hEnv (t : ℝ) (ht : t ∈ Icc a b) (i j : ι) : ‖G t i j‖ ≤ M := by
    refine (hEnvelope hp (hStrip i.1 t ht) (hStrip j.1 t ht) i.2 j.2).trans ?_
    rw [add_sub_add_right_eq_sub]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hDiff i.1 j.1)) hB).trans (le_max_right _ _)
  have hG (i j : ι) : ‖G b i j - G a i j‖ ≤ (1 + L) * K * R :=
    (hEntry hp (v i.1) (v j.1) hab (hStrip i.1) (hStrip j.1) i.2 j.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hDiff i.1 j.1)) hK) hR)
  have hd := norm_det_sub_le_of_bounded_entry (G b) (G a) hM
    (hEnv b ⟨hab, le_rfl⟩) (hEnv a ⟨le_rfl, hab⟩) hG
  rw [goeUnfoldedAtomDensity_eq_sqrt_oddKernel hp, goeUnfoldedAtomDensity_eq_sqrt_oddKernel hp, Real.norm_eq_abs]
  change |Real.sqrt (G b).det - Real.sqrt (G a).det| ≤ Real.sqrt (A * ((1 + L) * K) * R)
  refine (Real.abs_sqrt_sub_sqrt_le (G b).det (G a).det).trans (Real.sqrt_le_sqrt ?_)
  rw [← Real.norm_eq_abs]
  exact hd.trans_eq (by unfold A m; ring)

/-- `universalityperturbation2`: the finite GOE factorial test comparison
holds at every size with the same constant for both parities. -/
theorem exists_norm_goe_factorialTest_translate_sub_le_continuous {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {n : ℕ}, k ≤ n → ∀ {a b : ℝ}, a ≤ b →
      ∀ F : (Fin k → ℝ) → ℝ, Continuous F → HasCompactSupport F →
      (∀ v ∈ tsupport F, (∀ i j : Fin k, |v i - v j| ≤ L) ∧
        ∀ i t, t ∈ Icc a b → |goeHermiteMicroscopicScale n * (v i + t)| ≤ 1 / 2) →
      ‖factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - b)) -
        factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - a))‖ ≤
        Real.sqrt (C * ((Real.sqrt n)⁻¹ + (b - a) / n)) * ∫ v, ‖F v‖ := by
  obtain ⟨E, hE, hEven⟩ := exists_norm_evenGOE_factorialTest_translate_sub_le_continuous (k := k) hL
  obtain ⟨O, hO, hOdd⟩ := exists_norm_oddGOE_factorialTest_translate_sub_le_continuous k hL
  let C := max E O
  have hC : 0 ≤ C := hE.trans (le_max_left _ _)
  have hMonotone (n : ℕ) {a b : ℝ} (hab : a ≤ b) {c : ℝ} (hc : c ≤ C)
      (F : (Fin k → ℝ) → ℝ) :
      Real.sqrt (c * ((Real.sqrt n)⁻¹ + (b - a) / n)) * ∫ v, ‖F v‖ ≤
        Real.sqrt (C * ((Real.sqrt n)⁻¹ + (b - a) / n)) * ∫ v, ‖F v‖ := by
    have hR : 0 ≤ (Real.sqrt n)⁻¹ + (b - a) / n := by
      have := sub_nonneg.mpr hab
      positivity
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc hR))
      (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨C, hC, fun {n} hkn {a b} hab F hF hCompact hGeometry => ?_⟩
  rcases Nat.even_or_odd n with he | ⟨p, hp⟩
  · exact (hEven (hk.trans_le hkn) he hab F hF hCompact hGeometry).trans (hMonotone n hab (le_max_left _ _) F)
  · have hn : n = (p + p) + 1 := by omega
    rw [hn] at hGeometry ⊢
    exact (hOdd (p := p + p) ⟨p, rfl⟩ hab F hF hCompact hGeometry).trans
      (hMonotone ((p + p) + 1) hab (le_max_right _ _) F)

/-- Smooth-test form of the quantitative odd GOE translation bound. -/
theorem exists_norm_oddGOE_factorialTest_translate_sub_le (k : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {p : ℕ}, Even p → ∀ {a b : ℝ}, a ≤ b →
      ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∀ v ∈ tsupport F, (∀ i j : Fin k, |v i - v j| ≤ L) ∧
        ∀ i t, t ∈ Icc a b → |goeHermiteMicroscopicScale (p + 1) * (v i + t)| ≤ 1 / 2) →
      ‖factorialTest (goe (p + 1)) 0 (semicircleDensity 0) (fun v => F (fun i => v i - b)) -
        factorialTest (goe (p + 1)) 0 (semicircleDensity 0) (fun v => F (fun i => v i - a))‖ ≤
        Real.sqrt (C * ((Real.sqrt (p + 1 : ℕ))⁻¹ + (b - a) / (p + 1 : ℕ))) * ∫ v, ‖F v‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_oddGOE_factorialTest_translate_sub_le_continuous k hL
  exact ⟨C, hC, fun {p} hp {a b} hab F hF => h (p := p) hp (a := a) (b := b) hab F hF.continuous⟩

/-- Smooth-test form of the parity-independent GOE translation comparison. -/
theorem exists_norm_goe_factorialTest_translate_sub_le {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {n : ℕ}, k ≤ n → ∀ {a b : ℝ}, a ≤ b →
      ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∀ v ∈ tsupport F, (∀ i j : Fin k, |v i - v j| ≤ L) ∧
        ∀ i t, t ∈ Icc a b → |goeHermiteMicroscopicScale n * (v i + t)| ≤ 1 / 2) →
      ‖factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - b)) -
        factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - a))‖ ≤
        Real.sqrt (C * ((Real.sqrt n)⁻¹ + (b - a) / n)) * ∫ v, ‖F v‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_goe_factorialTest_translate_sub_le_continuous hk hL
  exact ⟨C, hC, fun {n} hn {a b} hab F hF => h (n := n) hn (a := a) (b := b) hab F hF.continuous⟩

end LevyProbe
