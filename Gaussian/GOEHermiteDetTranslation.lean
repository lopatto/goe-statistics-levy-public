module

public import Gaussian.GOEHermiteUnfoldedTranslation
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-! Determinant and square-root estimates for the translated unfolded Hermite kernel. -/

@[expose] public section

noncomputable section

open Set TauCeti
open scoped BigOperators

namespace LevyProbe

private theorem norm_prod_sub_le_of_unit {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → ℝ) {ε : ℝ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - (∏ i ∈ s, g i)‖ ≤ (s.card : ℝ) * ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    have hj := Finset.mem_insert_self j s
    have hs : s ⊆ insert j s := Finset.subset_insert j s
    have hind := ih (fun i hi => hf i (hs hi)) (fun i hi => hg i (hs hi)) (fun i hi => hfg i (hs hi))
    let F : ℝ := ∏ i ∈ s, f i
    let G : ℝ := ∏ i ∈ s, g i
    have hG : ‖G‖ ≤ 1 := by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i hi =>
        by simpa only [Real.norm_eq_abs] using hg i (hs hi)
    rw [Finset.prod_insert hjs, Finset.prod_insert hjs, Finset.card_insert_of_notMem hjs]
    change ‖f j * F - g j * G‖ ≤ _
    calc
      _ = ‖f j * (F - G) + (f j - g j) * G‖ := by congr 1; ring
      _ ≤ ‖f j‖ * ‖F - G‖ + ‖f j - g j‖ * ‖G‖ :=
        (norm_add_le _ _).trans (le_of_eq (by rw [norm_mul, norm_mul]))
      _ ≤ 1 * ((s.card : ℝ) * ε) + ε * 1 :=
        add_le_add (mul_le_mul (hf j hj) hind (norm_nonneg _) zero_le_one)
          (mul_le_mul (hfg j hj) hG (norm_nonneg _) ((norm_nonneg _).trans (hfg j hj)))
      _ = _ := by push_cast; ring

private theorem norm_det_sub_le_of_unit_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) {ε : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (hAB : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    ‖A.det - B.det‖ ≤ ((Fintype.card ι).factorial : ℝ) * (Fintype.card ι : ℝ) * ε := by
  simp only [Matrix.det_apply, ← Finset.sum_sub_distrib, ← smul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ σ : Equiv.Perm ι, (Fintype.card ι : ℝ) * ε := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_units_zsmul]
      simpa only [Finset.card_univ] using
        norm_prod_sub_le_of_unit Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i)
          (fun i _ => hA (σ i) i) (fun i _ => hB (σ i) i) (fun i _ => hAB (σ i) i)
    _ = _ := by simp [Fintype.card_perm, mul_assoc]

/-- A uniform entry bound and entrywise error give the corresponding determinant error. -/
theorem norm_det_sub_le_of_bounded_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) {M ε : ℝ} (hM : 1 ≤ M)
    (hA : ∀ i j, ‖A i j‖ ≤ M) (hB : ∀ i j, ‖B i j‖ ≤ M)
    (hAB : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    ‖A.det - B.det‖ ≤
      (M ^ Fintype.card ι * ((Fintype.card ι).factorial : ℝ) * (Fintype.card ι : ℝ)) * ε := by
  have hM₀ := zero_lt_one.trans_le hM
  let A' := M⁻¹ • A
  let B' := M⁻¹ • B
  have hA' (i j : ι) : ‖A' i j‖ ≤ 1 := by
    change ‖M⁻¹ * A i j‖ ≤ 1
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM₀)]
    exact (mul_le_mul_of_nonneg_left (hA i j) (inv_nonneg.mpr hM₀.le)).trans_eq (inv_mul_cancel₀ hM₀.ne')
  have hB' (i j : ι) : ‖B' i j‖ ≤ 1 := by
    change ‖M⁻¹ * B i j‖ ≤ 1
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM₀)]
    exact (mul_le_mul_of_nonneg_left (hB i j) (inv_nonneg.mpr hM₀.le)).trans_eq (inv_mul_cancel₀ hM₀.ne')
  have hAB' (i j : ι) : ‖A' i j - B' i j‖ ≤ ε := by
    change ‖M⁻¹ * A i j - M⁻¹ * B i j‖ ≤ ε
    rw [← mul_sub, norm_mul, Real.norm_eq_abs M⁻¹, abs_of_pos (inv_pos.mpr hM₀)]
    exact (mul_le_mul (inv_le_one_of_one_le₀ hM) (hAB i j) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hAA' : M • A' = A := by
    dsimp [A']
    rw [smul_smul, mul_inv_cancel₀ hM₀.ne', one_smul]
  have hBB' : M • B' = B := by
    dsimp [B']
    rw [smul_smul, mul_inv_cancel₀ hM₀.ne', one_smul]
  have hAdet : A.det = M ^ Fintype.card ι * A'.det :=
    (congrArg Matrix.det hAA').symm.trans (Matrix.det_smul A' M)
  have hBdet : B.det = M ^ Fintype.card ι * B'.det :=
    (congrArg Matrix.det hBB').symm.trans (Matrix.det_smul B' M)
  calc
    _ = M ^ Fintype.card ι * ‖A'.det - B'.det‖ := by
      rw [hAdet, hBdet, ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hM₀.le _)]
    _ ≤ M ^ Fintype.card ι * (((Fintype.card ι).factorial : ℝ) * (Fintype.card ι : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left (norm_det_sub_le_of_unit_entry A' B' hA' hB' hAB') (pow_nonneg hM₀.le _)
    _ = _ := by ring

private theorem norm_goeHermiteUnfoldedKernel_le_of_difference {n : ℕ} (hn : 0 < n)
    {x y L : ℝ} (hx : |goeHermiteMicroscopicScale n * x| ≤ 1 / 2)
    (hy : |goeHermiteMicroscopicScale n * y| ≤ 1 / 2) (hxy : |x - y| ≤ L) (p q : Fin 2) :
    ‖goeHermiteUnfoldedKernel n x y p q‖ ≤ goeHermiteUnfoldedKernelBound (L / 2) := by
  let d := goeHermiteMicroscopicScale n
  let C := hermiteFunction 0 0 ^ 2
  let B := goeHermiteUnfoldedKernelBound (L / 2)
  have hd : 0 < d := goeHermiteMicroscopicScale_pos hn
  have hC : 0 ≤ C := sq_nonneg _
  have hL : 0 ≤ L := (abs_nonneg _).trans hxy
  have hds : d * Real.sqrt n ≤ Real.pi := goeHermiteMicroscopicScale_mul_sqrt_le hn
  have hd₂ : d ^ 2 * (n : ℝ) ≤ Real.pi ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ d * Real.sqrt n) hds 2
    simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] using h
  have hS {u v : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
      |d * goeHermiteS n u v| ≤ B := by
    rw [abs_mul, abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left (abs_goeHermiteS_le n hu hv) hd.le).trans ?_
    have h := mul_le_mul_of_nonneg_left hds (by positivity : 0 ≤ 20 * C)
    dsimp [B, goeHermiteUnfoldedKernelBound, C] at *
    nlinarith only [h, show 0 ≤ 14 * hermiteFunction 0 0 ^ 2 * Real.pi ^ 2 by positivity,
      show 0 ≤ 40 * hermiteFunction 0 0 ^ 2 * Real.pi * (L / 2) by positivity]
  have hSD : |d ^ 2 * goeHermiteSD n (d * x) (d * y)| ≤ B := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg d)]
    refine (mul_le_mul_of_nonneg_left (abs_goeHermiteSD_le hn hx hy) (sq_nonneg _)).trans ?_
    have h := mul_le_mul_of_nonneg_left hd₂ (by positivity : 0 ≤ 14 * C)
    dsimp [B, goeHermiteUnfoldedKernelBound, C] at *
    nlinarith only [h, show 0 ≤ 20 * hermiteFunction 0 0 ^ 2 * Real.pi by positivity,
      show 0 ≤ 40 * hermiteFunction 0 0 ^ 2 * Real.pi * (L / 2) by positivity]
  have hsign : |goeKernelSign x y| ≤ 1 / 2 := by unfold goeKernelSign; split_ifs <;> norm_num
  have hIS : |goeHermiteIS n (d * x) (d * y) - goeKernelSign x y| ≤ B := by
    refine (abs_sub _ _).trans (add_le_add (abs_goeHermiteIS_le n hx hy) hsign) |>.trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos hd]
    have hh := mul_le_mul hds hxy (abs_nonneg _) Real.pi_pos.le
    have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 20 * C)
    dsimp [B, goeHermiteUnfoldedKernelBound, C] at *
    nlinarith only [hh', show 0 ≤ 20 * hermiteFunction 0 0 ^ 2 * Real.pi by positivity,
      show 0 ≤ 14 * hermiteFunction 0 0 ^ 2 * Real.pi ^ 2 by positivity]
  fin_cases p <;> fin_cases q <;> rw [Real.norm_eq_abs]
  · exact hS hx hy
  · exact hSD
  · exact hIS
  · exact hS hy hx

/-- The determinant of the unfolded, balanced matrix kernel, whose square
root is the candidate factorial density in the finite GOE kernel formula. -/
def goeHermiteUnfoldedDet {k : ℕ} (n : ℕ) (v : Fin k → ℝ) : ℝ :=
  (Matrix.of fun i j : Fin k × Fin 2 =>
    goeHermiteUnfoldedKernel n (v i.1) (v j.1) i.2 j.2).det

/-- `universalityperturbation2`: uniform translation of the square root of the
finite Hermite block determinant when the unfolded coordinate differences are bounded. -/
theorem exists_abs_sqrt_goeHermiteUnfoldedDet_translate_sub_le (k : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {n : ℕ}, 0 < n → ∀ (v : Fin k → ℝ) {a b : ℝ}, a ≤ b →
      (∀ i j : Fin k, |v i - v j| ≤ L) →
      (∀ i t, t ∈ Icc a b → |goeHermiteMicroscopicScale n * (v i + t)| ≤ 1 / 2) →
      |Real.sqrt (goeHermiteUnfoldedDet n (fun i => v i + b)) -
          Real.sqrt (goeHermiteUnfoldedDet n (fun i => v i + a))| ≤
        Real.sqrt (C * ((Real.sqrt n)⁻¹ + (b - a) / n)) := by
  obtain ⟨K,hK,hKbound⟩ := exists_norm_goeHermiteUnfoldedKernel_translate_sub_le
  let ι := Fin k × Fin 2
  let m := Fintype.card ι
  let M := max 1 (goeHermiteUnfoldedKernelBound (L / 2))
  let A := M ^ m * (m.factorial : ℝ) * (m : ℝ)
  have hM : 1 ≤ M := le_max_left _ _
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * ((1 + L) * K), by positivity, fun {n} hn v {a b} hab hdiff hstrip => ?_⟩
  let R := (Real.sqrt (n : ℝ))⁻¹ + (b - a) / n
  let G (t : ℝ) : Matrix ι ι ℝ := Matrix.of fun i j =>
    goeHermiteUnfoldedKernel n (v i.1 + t) (v j.1 + t) i.2 j.2
  have hR : 0 ≤ R := by unfold R; have := sub_nonneg.mpr hab; positivity
  have hEnv (t : ℝ) (ht : t ∈ Icc a b) (i j : ι) : ‖G t i j‖ ≤ M := by
    have hij : |(v i.1 + t) - (v j.1 + t)| ≤ L := by
      rw [add_sub_add_right_eq_sub]
      exact hdiff i.1 j.1
    exact (norm_goeHermiteUnfoldedKernel_le_of_difference hn (hstrip i.1 t ht) (hstrip j.1 t ht)
      hij i.2 j.2).trans (le_max_right _ _)
  have hG (i j : ι) : ‖G b i j - G a i j‖ ≤ (1 + L) * K * R := by
    refine (hKbound hn (v i.1) (v j.1) hab (hstrip i.1) (hstrip j.1) i.2 j.2).trans ?_
    apply mul_le_mul_of_nonneg_right _ hR
    exact mul_le_mul_of_nonneg_right (by
      simpa only [add_comm] using add_le_add_left (hdiff i.1 j.1) 1) hK
  have hd := norm_det_sub_le_of_bounded_entry (G b) (G a) hM
    (hEnv b ⟨hab,le_rfl⟩) (hEnv a ⟨le_rfl,hab⟩) hG
  change |Real.sqrt (G b).det - Real.sqrt (G a).det| ≤ Real.sqrt (A * ((1 + L) * K) * R)
  refine (Real.abs_sqrt_sub_sqrt_le (G b).det (G a).det).trans (Real.sqrt_le_sqrt ?_)
  rw [← Real.norm_eq_abs]
  exact hd.trans_eq (by unfold A m; ring)

end LevyProbe
