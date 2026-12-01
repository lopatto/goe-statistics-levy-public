module

public import Gaussian.GOEHermiteOddUnfoldedBounds
public import Gaussian.GOEHermiteUnfoldedTranslation

/-! Simultaneous central translation of the unfolded odd GOE kernel, via
the preceding even kernel and the uniform bound on the two rank corrections. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

private def goeHermiteBlockScale (r : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 then if j = 0 then r else r ^ 2 else if j = 0 then 1 else r

private theorem goeEvenHermiteKernelAtOddScale_eq_rescaled {p : ℕ} (hp : 0 < p)
    (x y : ℝ) (i j : Fin 2) :
    let r := goeHermiteMicroscopicScale (p + 1) / goeHermiteMicroscopicScale p
    goeEvenHermiteKernelAtOddScale p x y i j =
      goeHermiteBlockScale r i j * goeHermiteUnfoldedKernel p (r * x) (r * y) i j := by
  intro r
  let d := goeHermiteMicroscopicScale (p + 1)
  let e := goeHermiteMicroscopicScale p
  have he : 0 < e := goeHermiteMicroscopicScale_pos hp
  have hr : 0 < r := div_pos (goeHermiteMicroscopicScale_pos (Nat.succ_pos p)) he
  have hs : r * e = d := div_mul_cancel₀ d he.ne'
  have hs₂ : r ^ 2 * e ^ 2 = d ^ 2 := by rw [← mul_pow, hs]
  have heR (z : ℝ) : e * (r * z) = d * z := by rw [← mul_assoc, mul_comm e r, hs]
  have hSign : goeKernelSign (r * x) (r * y) = goeKernelSign x y := by
    simp only [goeKernelSign, mul_lt_mul_iff_of_pos_left hr]
  fin_cases i <;> fin_cases j
  · change d * goeHermiteS p (d * x) (d * y) =
      r * (e * goeHermiteS p (e * (r * x)) (e * (r * y)))
    rw [heR, heR, ← mul_assoc, hs]
  · change d ^ 2 * goeHermiteSD p (d * x) (d * y) =
      r ^ 2 * (e ^ 2 * goeHermiteSD p (e * (r * x)) (e * (r * y)))
    rw [heR, heR, ← mul_assoc, hs₂]
  · change goeHermiteIS p (d * x) (d * y) - goeKernelSign x y =
      1 * (goeHermiteIS p (e * (r * x)) (e * (r * y)) - goeKernelSign (r * x) (r * y))
    rw [heR, heR, hSign, one_mul]
  · change d * goeHermiteS p (d * y) (d * x) =
      r * (e * goeHermiteS p (e * (r * y)) (e * (r * x)))
    rw [heR, heR, ← mul_assoc, hs]

private theorem exists_norm_goeEvenHermiteKernelAtOddScale_translate_sub_le :
    ∃ C ≥ 0, ∀ (p : ℕ) (x y : ℝ) {a b : ℝ}, a ≤ b →
      (∀ t ∈ Icc a b, |goeHermiteMicroscopicScale (p + 1) * (x + t)| ≤ 1 / 2) →
      (∀ t ∈ Icc a b, |goeHermiteMicroscopicScale (p + 1) * (y + t)| ≤ 1 / 2) →
      ∀ i j : Fin 2,
      ‖goeEvenHermiteKernelAtOddScale p (x + b) (y + b) i j -
        goeEvenHermiteKernelAtOddScale p (x + a) (y + a) i j‖ ≤
        (1 + |x - y|) * C * ((Real.sqrt (p + 1 : ℕ))⁻¹ + (b - a) / (p + 1 : ℕ)) := by
  obtain ⟨K, hK, hEven⟩ := exists_norm_goeHermiteUnfoldedKernel_translate_sub_le
  refine ⟨2 * K, by positivity, fun p x y {a b} hab hx hy i j => ?_⟩
  have hab₀ : 0 ≤ b - a := sub_nonneg.mpr hab
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hSign : goeKernelSign (x + b) (y + b) = goeKernelSign (x + a) (y + a) := by
      simp only [goeKernelSign, add_lt_add_iff_right]
    fin_cases i <;> fin_cases j <;>
      simp [goeEvenHermiteKernelAtOddScale, goeHermiteS, goeHermiteSD, goeHermiteIS, hSign] <;>
      positivity
  let d := goeHermiteMicroscopicScale (p + 1)
  let e := goeHermiteMicroscopicScale p
  let r := d / e
  let S := Real.sqrt (p : ℝ)
  let R := Real.sqrt (p + 1 : ℕ)
  let τ := R⁻¹ + (b - a) / (p + 1 : ℕ)
  have he : 0 < e := goeHermiteMicroscopicScale_pos hp
  have hd : 0 < d := goeHermiteMicroscopicScale_pos (Nat.succ_pos p)
  have hr : 0 < r := div_pos hd he
  have hr₁ : r ≤ 1 := by
    apply (div_le_one he).2
    unfold d e goeHermiteMicroscopicScale
    refine div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
    push_cast
    linarith
  have hs : e * r = d := by rw [mul_comm]; exact div_mul_cancel₀ d he.ne'
  have hWindow (u : ℝ) (hu : ∀ t ∈ Icc a b, |d * (u + t)| ≤ 1 / 2) :
      ∀ t ∈ Icc (r * a) (r * b), |e * (r * u + t)| ≤ 1 / 2 := by
    intro t ht
    have ht' : t / r ∈ Icc a b := by
      exact ⟨(le_div_iff₀ hr).2 (by simpa only [mul_comm a r] using ht.1),
        (div_le_iff₀ hr).2 (by simpa only [mul_comm b r] using ht.2)⟩
    have htR : r * (t / r) = t := by field_simp [hr.ne']
    have hArg : e * (r * u + t) = d * (u + t / r) := by
      calc
        _ = e * (r * (u + t / r)) := by rw [mul_add r u (t / r), htR]
        _ = (e * r) * (u + t / r) := by rw [← mul_assoc]
        _ = _ := by rw [hs]
    rw [hArg]
    exact hu _ ht'
  have hSeparation : |r * x - r * y| ≤ |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_left (abs_nonneg _) hr₁
  have hS : 0 < S := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hp₁ : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hRoots : R ≤ 2 * S := by
    apply (sq_le_sq₀ hR.le (by positivity)).mp
    rw [mul_pow, show R ^ 2 = ((p + 1 : ℕ) : ℝ) from Real.sq_sqrt (by positivity),
      show S ^ 2 = (p : ℝ) from Real.sq_sqrt (Nat.cast_nonneg p)]
    push_cast
    linarith only [hp₁]
  have hInv : S⁻¹ ≤ 2 * R⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div S]
    apply (div_le_div_iff₀ hS hR).2
    simpa only [one_mul] using hRoots
  have hTime₀ : r * b - r * a ≤ b - a := by
    rw [← mul_sub]
    exact mul_le_of_le_one_left hab₀ hr₁
  have hTime : (r * b - r * a) / (p : ℝ) ≤ 2 * ((b - a) / (p + 1 : ℕ)) := by
    refine (div_le_div_of_nonneg_right hTime₀ (Nat.cast_nonneg p)).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr hp) (by positivity)).2
    push_cast
    have h := mul_le_mul_of_nonneg_left (show (p : ℝ) + 1 ≤ 2 * (p : ℝ) by linarith only [hp₁]) hab₀
    linarith only [h]
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have hWeight : ‖goeHermiteBlockScale r i j‖ ≤ 1 := by
    have hr₂ : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr₁
    fin_cases i <;> fin_cases j <;>
      simp [goeHermiteBlockScale, Real.norm_eq_abs, abs_of_nonneg hr.le, hr₁, hr₂]
  have hΔ : 0 ≤ r * b - r * a := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hab hr.le)
  have hPoint := hEven hp (r * x) (r * y) (mul_le_mul_of_nonneg_left hab hr.le)
    (hWindow x hx) (hWindow y hy) i j
  rw [goeEvenHermiteKernelAtOddScale_eq_rescaled hp, goeEvenHermiteKernelAtOddScale_eq_rescaled hp]
  simp only [mul_add]
  rw [← mul_sub, norm_mul]
  calc
    _ ≤ ‖goeHermiteUnfoldedKernel p (r * x + r * b) (r * y + r * b) i j -
        goeHermiteUnfoldedKernel p (r * x + r * a) (r * y + r * a) i j‖ := by
      exact mul_le_of_le_one_left (norm_nonneg _) hWeight
    _ ≤ (1 + |r * x - r * y|) * K * (S⁻¹ + (r * b - r * a) / p) := hPoint
    _ ≤ (1 + |x - y|) * K * (2 * τ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add le_rfl hSeparation) hK)
        (by unfold τ; linarith only [hInv, hTime]) (by positivity) (by positivity)
    _ = _ := by unfold τ; ring

/-- `universalityperturbation2`: the simultaneous odd-kernel translation
has the same uniform central-window rate as the even formula. -/
theorem exists_norm_goeOddHermiteUnfoldedKernel_translate_sub_le :
    ∃ C ≥ 0, ∀ {p : ℕ}, Even p → ∀ (x y : ℝ) {a b : ℝ}, a ≤ b →
      (∀ t ∈ Icc a b, |goeHermiteMicroscopicScale (p + 1) * (x + t)| ≤ 1 / 2) →
      (∀ t ∈ Icc a b, |goeHermiteMicroscopicScale (p + 1) * (y + t)| ≤ 1 / 2) →
      ∀ i j : Fin 2,
      ‖goeOddHermiteUnfoldedKernel p (x + b) (y + b) i j -
        goeOddHermiteUnfoldedKernel p (x + a) (y + a) i j‖ ≤
        (1 + |x - y|) * C * ((Real.sqrt (p + 1 : ℕ))⁻¹ + (b - a) / (p + 1 : ℕ)) := by
  obtain ⟨A, hA, hEven⟩ := exists_norm_goeEvenHermiteKernelAtOddScale_translate_sub_le
  obtain ⟨B, hB, hDiff⟩ := exists_norm_goeOddHermiteUnfoldedKernel_sub_evenScale_le
  refine ⟨A + 2 * B, by positivity, fun {p} hp x y {a b} hab hx hy i j => ?_⟩
  let O (t : ℝ) := goeOddHermiteUnfoldedKernel p (x + t) (y + t) i j
  let E (t : ℝ) := goeEvenHermiteKernelAtOddScale p (x + t) (y + t) i j
  let S := (Real.sqrt (p + 1 : ℕ))⁻¹
  let τ := S + (b - a) / (p + 1 : ℕ)
  let D := 1 + |x - y|
  have hD : 0 ≤ D := by positivity
  have hτ : S ≤ τ := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hab) (by positivity))
  have hClose (t : ℝ) (ht : t ∈ Icc a b) : ‖O t - E t‖ ≤ D * B * S := by
    simpa only [O, E, D, S, add_sub_add_right_eq_sub] using hDiff hp (hx t ht) (hy t ht) i j
  have hEven' : ‖E b - E a‖ ≤ D * A * τ := hEven p x y hab hx hy i j
  change ‖O b - O a‖ ≤ D * (A + 2 * B) * τ
  calc
    _ = ‖(O b - E b) + (E b - E a) + (E a - O a)‖ := by congr 1; ring
    _ ≤ ‖O b - E b‖ + ‖E b - E a‖ + ‖E a - O a‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ D * B * S + D * A * τ + D * B * S := by
      rw [norm_sub_rev (E a)]
      exact add_le_add (add_le_add (hClose b ⟨hab, le_rfl⟩) hEven') (hClose a ⟨le_rfl, hab⟩)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hτ (mul_nonneg hD hB)
      linarith only [h]

end LevyProbe
