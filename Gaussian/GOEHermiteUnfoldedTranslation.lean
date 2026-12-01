module

public import Gaussian.GOEHermiteProjectionTranslation
public import Gaussian.GOEKernelScale

/-! Common translations of the unfolded GOE Hermite kernel preserve its
microscopic size, uniformly as the center moves within the oscillator window. -/

@[expose] public section

noncomputable section

open Set TauCeti

namespace LevyProbe

/-- `universalityperturbation2`: in a central oscillator strip, a common translation
changes all four unfolded Hermite blocks by at most the specified microscopic bound. -/
theorem norm_goeHermiteUnfoldedKernel_translate_sub_le {n : ℕ} (hn : 0 < n) (x y : ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, |goeHermiteMicroscopicScale n * (x + t)| ≤ 1 / 2)
    (hy : ∀ t ∈ Icc a b, |goeHermiteMicroscopicScale n * (y + t)| ≤ 1 / 2)
    (p q : Fin 2) :
    let d := goeHermiteMicroscopicScale n
    let C := hermiteFunction 0 0 ^ 2
    ‖goeHermiteUnfoldedKernel n (x + b) (y + b) p q -
        goeHermiteUnfoldedKernel n (x + a) (y + a) p q‖ ≤
      (1 + |x - y|) * (d * (16 * C * (d * (b - a)) + 8 * C) +
        d ^ 2 * ((16 * C * Real.sqrt n) * (d * (b - a)) + 16 * C)) := by
  intro d C
  have hd : 0 < d := goeHermiteMicroscopicScale_pos hn
  have hab' : d * a ≤ d * b := mul_le_mul_of_nonneg_left hab hd.le
  have hopen (u : ℝ) (hu : ∀ t ∈ Icc a b, |d * (u + t)| ≤ 1 / 2)
      (t : ℝ) (ht : t ∈ Icc (d * a) (d * b)) : |d * u + t| ≤ 1 / 2 := by
    have htd : t / d ∈ Icc a b :=
      ⟨(le_div_iff₀ hd).2 (by linarith [ht.1]), (div_le_iff₀ hd).2 (by linarith [ht.2])⟩
    have hmul : d * (t / d) = t := by field_simp [hd.ne']
    simpa only [mul_add, hmul] using hu (t / d) htd
  have hscale : d * b - d * a = d * (b - a) := by ring
  let V := 16 * C * (d * (b - a)) + 8 * C
  let W := (16 * C * Real.sqrt n) * (d * (b - a)) + 16 * C
  have hC : 0 ≤ C := sq_nonneg _
  have hΔ : 0 ≤ b - a := sub_nonneg.mpr hab
  have hV : 0 ≤ V := by unfold V; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hS (u v : ℝ)
      (hu : ∀ t ∈ Icc a b, |d * (u + t)| ≤ 1 / 2)
      (hv : ∀ t ∈ Icc a b, |d * (v + t)| ≤ 1 / 2) :
      |d * goeHermiteS n (d * (u + b)) (d * (v + b)) -
        d * goeHermiteS n (d * (u + a)) (d * (v + a))| ≤ d * V := by
    rw [← mul_sub, abs_mul, abs_of_pos hd]
    apply mul_le_mul_of_nonneg_left _ hd.le
    have h := abs_goeHermiteS_translate_sub_le n (d * u) (d * v) hab' (hopen u hu) (hopen v hv)
    rw [hscale] at h
    simp only [mul_add] at hv ⊢
    refine h.trans ?_
    unfold V
    have hsa := hv a ⟨le_rfl,hab⟩
    have hsb := hv b ⟨hab,le_rfl⟩
    dsimp only [C]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hsa hsb)
      (show 0 ≤ 8 * hermiteFunction 0 0 ^ 2 by positivity)]
  have hSD :
      |d ^ 2 * goeHermiteSD n (d * (x + b)) (d * (y + b)) -
        d ^ 2 * goeHermiteSD n (d * (x + a)) (d * (y + a))| ≤ d ^ 2 * W := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg d)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg d)
    have h := abs_goeHermiteSD_translate_sub_le hn (d * x) (d * y) hab' (hopen x hx) (hopen y hy)
    rw [hscale] at h
    simpa only [mul_add d, W, C] using h
  have hIS :
      |goeHermiteIS n (d * (x + b)) (d * (y + b)) -
        goeHermiteIS n (d * (x + a)) (d * (y + a))| ≤ (d * V) * |x - y| := by
    have h := abs_goeHermiteIS_translate_sub_le n (d * x) (d * y) hab' (hopen x hx) (hopen y hy)
    rw [hscale, ← mul_sub d, abs_mul, abs_of_pos hd] at h
    simp only [mul_add d] at hy ⊢
    refine h.trans ?_
    have hV' : 16 * C * (d * (b - a)) +
        8 * C * (|d * y + d * b| + |d * y + d * a|) ≤ V := by
      unfold V
      have hsa : |d * y + d * a| ≤ 1 / 2 := hopen y hy (d * a) ⟨le_rfl,hab'⟩
      have hsb : |d * y + d * b| ≤ 1 / 2 := hopen y hy (d * b) ⟨hab',le_rfl⟩
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hsb hsa) (show 0 ≤ 8 * C by positivity)]
    calc
      _ ≤ V * (d * |x - y|) := by
        exact mul_le_mul_of_nonneg_right hV' (mul_nonneg hd.le (abs_nonneg (x - y)))
      _ = _ := by ring
  have hsign (t : ℝ) : goeKernelSign (x + t) (y + t) = goeKernelSign x y := by
    simp only [goeKernelSign, add_lt_add_iff_right]
  have hBd : 0 ≤ d * V := mul_nonneg hd.le hV
  have hBdd : 0 ≤ d ^ 2 * W := mul_nonneg (sq_nonneg _) hW
  have hCommon : 1 ≤ 1 + |x - y| := le_add_of_nonneg_right (abs_nonneg _)
  have hfirst : d * V ≤ (1 + |x - y|) * (d * V + d ^ 2 * W) :=
    (le_add_of_nonneg_right hBdd).trans (le_mul_of_one_le_left (add_nonneg hBd hBdd) hCommon)
  have hsecond : d ^ 2 * W ≤ (1 + |x - y|) * (d * V + d ^ 2 * W) :=
    (le_add_of_nonneg_left hBd).trans (le_mul_of_one_le_left (add_nonneg hBd hBdd) hCommon)
  have hthird : (d * V) * |x - y| ≤ (1 + |x - y|) * (d * V + d ^ 2 * W) := by
    rw [mul_comm (d * V)]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right hBdd) hBd
      (zero_le_one.trans hCommon)
  change _ ≤ (1 + |x - y|) * (d * V + d ^ 2 * W)
  fin_cases p <;> fin_cases q <;> rw [Real.norm_eq_abs]
  · exact (hS x y hx hy).trans hfirst
  · exact hSD.trans hsecond
  · let I (t : ℝ) := goeHermiteIS n (d * (x + t)) (d * (y + t))
    change |(I b - goeKernelSign (x + b) (y + b)) -
      (I a - goeKernelSign (x + a) (y + a))| ≤ _
    rw [hsign b, hsign a, show (I b - goeKernelSign x y) - (I a - goeKernelSign x y) = I b - I a by ring]
    exact hIS.trans hthird
  · exact (hS y x hy hx).trans hfirst

/-- `universalityperturbation2`: the quantitative GOE kernel translation estimate
has order `n^(-1/2) + (b-a)/n` at bounded differences of the unfolded arguments. -/
theorem exists_norm_goeHermiteUnfoldedKernel_translate_sub_le :
    ∃ K ≥ 0, ∀ {n : ℕ}, 0 < n → ∀ (x y : ℝ) {a b : ℝ}, a ≤ b →
      (∀ t ∈ Icc a b, |goeHermiteMicroscopicScale n * (x + t)| ≤ 1 / 2) →
      (∀ t ∈ Icc a b, |goeHermiteMicroscopicScale n * (y + t)| ≤ 1 / 2) →
      ∀ p q : Fin 2,
      ‖goeHermiteUnfoldedKernel n (x + b) (y + b) p q -
          goeHermiteUnfoldedKernel n (x + a) (y + a) p q‖ ≤
        (1 + |x - y|) * K * ((Real.sqrt n)⁻¹ + (b - a) / n) := by
  let π := Real.pi
  let C := hermiteFunction 0 0 ^ 2
  let K := 16 * C * π ^ 2 + 8 * C * π + 16 * C * π ^ 3 + 16 * C * π ^ 2
  have hπ : 0 < π := Real.pi_pos
  have hC : 0 ≤ C := sq_nonneg _
  refine ⟨K, by unfold K; positivity, fun {n} hn x y {a b} hab hx hy p q => ?_⟩
  let d := goeHermiteMicroscopicScale n
  let R := Real.sqrt (n : ℝ)
  let D := b - a
  have hd : 0 < d := goeHermiteMicroscopicScale_pos hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hR : 0 < R := Real.sqrt_pos.mpr hn₀
  have hR₂ : R ^ 2 = n := Real.sq_sqrt hn₀.le
  have hR₁ : 1 ≤ R := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn₁
  have hRN : R ≤ (n : ℝ) := by nlinarith only [hR₁,hR₂,hR.le]
  have hD : 0 ≤ D := sub_nonneg.mpr hab
  have hπR := goeHermiteMicroscopicScale_mul_sqrt_le hn
  change d * R ≤ π at hπR
  have hd₁ : d ≤ π * R⁻¹ := by rw [← div_eq_mul_inv]; exact (le_div_iff₀ hR).2 hπR
  have hd₂ : d ^ 2 ≤ π ^ 2 / n := by
    apply (le_div_iff₀ hn₀).2
    have h := pow_le_pow_left₀ (show 0 ≤ d * R by positivity) hπR 2
    rwa [mul_pow,hR₂] at h
  have hd₃ : d ^ 3 * R ≤ π ^ 3 / n := calc
    _ = (d ^ 2) * (d * R) := by ring
    _ ≤ (π ^ 2 / n) * π := mul_le_mul hd₂ hπR (by positivity) (by positivity)
    _ = _ := by ring
  have hi : (n : ℝ)⁻¹ ≤ R⁻¹ := inv_anti₀ hR hRN
  have hd₂' : d ^ 2 ≤ π ^ 2 * R⁻¹ := hd₂.trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hi (sq_nonneg _))
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd₂ hD)
    (show 0 ≤ 16 * C by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hd₁ (show 0 ≤ 8 * C by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd₃ hD)
    (show 0 ≤ 16 * C by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hd₂' (show 0 ≤ 16 * C by positivity)
  have hV : d * (16 * C * (d * D) + 8 * C) +
      d ^ 2 * ((16 * C * R) * (d * D) + 16 * C) ≤
        K * (R⁻¹ + D / n) := by
    have hnon₁ : 0 ≤ (16 * C * π ^ 2 + 16 * C * π ^ 3) * R⁻¹ := by positivity
    have hnon₂ : 0 ≤ (8 * C * π + 16 * C * π ^ 2) * (D / n) := by positivity
    unfold K
    simp only [div_eq_mul_inv] at h₁ h₃ hnon₂ ⊢
    nlinarith only [h₁,h₂,h₃,h₄,hnon₁,hnon₂]
  have h := norm_goeHermiteUnfoldedKernel_translate_sub_le hn x y hab hx hy p q
  refine h.trans ?_
  change _ ≤ (1 + |x - y|) * K * (R⁻¹ + D / n)
  calc
    _ ≤ (1 + |x - y|) * (K * (R⁻¹ + D / n)) :=
      mul_le_mul_of_nonneg_left hV (show 0 ≤ 1 + |x - y| by positivity)
    _ = _ := by ring

end LevyProbe
