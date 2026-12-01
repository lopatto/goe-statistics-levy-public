module

public import Gaussian.GOECentralRankApproximation
public import Gaussian.DysonOUForward

/-! The additive GOE endpoint remains on the same microscopic lattice. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- `universalityperturbation2`: at any prescribed short comparison time,
the actual additive GOE law has an arbitrary-power central lattice event.
The proof uses its exact positive dilation of the original GOE law. -/
theorem exists_eventually_additive_goe_central_cauchy_grid {ξ ω₀ ω₁ K : ℝ}
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hω₀₁ : ω₀ ≤ 1)
    (hω₁ : ω₁ < ω₀/3) (hK : 0 ≤ K) (D : ℝ) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ K*(n : ℝ)^(ω₁-1) →
      ∃ good : Set (Fin n → ℝ), MeasurableSet good ∧
        ((gaussianMixture (goe n) h).map ascendingGOEEigenvalue).real goodᶜ ≤ (n : ℝ)^(-D) ∧
        ∀ y ∈ good, ∀ i : Fin n,
          let d := (i : ℝ)-(((n-1)/2 : ℕ) : ℝ)
          |d| ≤ (n : ℝ)^(ω₀/2) → |y i-(d/(n : ℝ))/semicircleDensity 0| ≤ C*(n : ℝ)^(ξ-1) := by
  have hθ : ω₀/2 < 1 := by linarith only [hω₀₁]
  have hω₁₁ : ω₁ < 1 := by linarith only [hω₁,hω₀₁]
  obtain ⟨Cg,hCg,hGo⟩ := exists_eventually_goe_central_rank_grid_le hξ hξ₁ hθ D
  let ρ := semicircleDensity 0
  have hρ : 0 < ρ := by dsimp only [ρ]; rw [semicircleDensity_zero]; positivity
  let C := 4*Cg+K/ρ
  have hC : 0 < C := by dsimp only [C]; positivity
  have hSmall := ((tendsto_rpow_neg_atTop (sub_pos.mpr hω₁₁)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_le_const
      (show (0:ℝ) < 1/(K+1) by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hSmall,hGo] with n hn hSmall_n hGo_n
  intro h hh hHi
  let N : ℝ := n
  let d (i : Fin n) : ℝ := (i : ℝ)-(((n-1)/2 : ℕ) : ℝ)
  let q (i : Fin n) : ℝ := d i/N
  let a := dysonOUScale h
  let good : Set (Fin n → ℝ) := {y | ∀ i : Fin n, |d i| ≤ N^(ω₀/2) → |y i-q i/ρ| ≤ C*N^(ξ-1)}
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hNp := zero_lt_one.trans_le hN₁
  have hTiny : N^(ω₁-1) ≤ 1/(K+1) := by
    change N^(-(1-ω₁)) ≤ 1/(K+1) at hSmall_n
    simpa only [neg_sub] using hSmall_n
  have hh₁ : h ≤ 1 := hHi.trans ((mul_le_mul_of_nonneg_left hTiny hK).trans (by
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)))
  have ha : 0 < a := dysonOUScale_pos hh
  have ha₁ : 1 ≤ a := by
    have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+h by linarith only [hh])
    simpa only [a,dysonOUScale,Real.sqrt_one] using h
  have haClose : a-1 ≤ h := by
    have hSq : a^2 = 1+h := Real.sq_sqrt (by positivity)
    have hProd : a ≤ a*a := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha₁ ha.le
    nlinarith only [hSq,hProd]
  have ha₂ : a ≤ 2 := by linarith only [haClose,hh₁]
  have hNice : MeasurableSet good := by
    have hForm : good = ⋂ i : Fin n, {y : Fin n → ℝ | |d i| ≤ N^(ω₀/2) → |y i-q i/ρ| ≤ C*N^(ξ-1)} := by
      ext y
      simp [good]
    rw [hForm]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : |d i| ≤ N^(ω₀/2)
    · have hEval : Measurable (fun y : Fin n → ℝ => y i) := measurable_pi_apply i
      simpa only [hi,true_implies] using
        (measurableSet_le (hEval.sub_const (q i/ρ)).abs measurable_const :
          MeasurableSet {y : Fin n → ℝ | |y i-q i/ρ| ≤ C*N^(ξ-1)})
    · simp [hi]
  obtain ⟨G,_,hFail,hGrid⟩ := hGo_n
  have hFrom (x : UpperEntries n) (hx : x ∈ G) : a • ascendingGOEEigenvalue x ∈ good := by
    intro i hi
    have hOrig : |ascendingGOEEigenvalue x i-q i/ρ| ≤ Cg*(N^(ξ-1)+(q i)^2) := hGrid x hx i hi
    have hQ : |q i| ≤ N^(ω₀/2-1) := by
      dsimp only [q]
      rw [abs_div,abs_of_pos hNp,Real.rpow_sub hNp,Real.rpow_one]
      exact div_le_div_of_nonneg_right hi hNp.le
    have hQSq : (q i)^2 ≤ N^(ξ-1) := by
      calc
        _ = |q i|^2 := (sq_abs _).symm
        _ ≤ (N^(ω₀/2-1))^2 := pow_le_pow_left₀ (abs_nonneg _) hQ 2
        _ = N^(ω₀-2) := by rw [← Real.rpow_mul_natCast hNp.le]; congr 1; push_cast; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hω₀₁,hξ])
    have hError : h*|q i| ≤ K*N^(ξ-1) := by
      calc
        _ ≤ (K*N^(ω₁-1))*N^(ω₀/2-1) := mul_le_mul hHi hQ (abs_nonneg _) (by positivity)
        _ = K*N^(ω₁-1+(ω₀/2-1)) := by rw [mul_assoc,← Real.rpow_add hNp]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁
          (by linarith only [hω₀₁,hω₁,hξ])) hK
    change |a*ascendingGOEEigenvalue x i-q i/ρ| ≤ C*N^(ξ-1)
    rw [show a*ascendingGOEEigenvalue x i-q i/ρ =
      a*(ascendingGOEEigenvalue x i-q i/ρ)+(a-1)*(q i/ρ) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos ha,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha₁),abs_div,abs_of_pos hρ]
    calc
      _ ≤ 2*(Cg*(N^(ξ-1)+N^(ξ-1)))+h*(|q i|/ρ) := add_le_add
        (mul_le_mul ha₂ (hOrig.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hQSq) hCg.le))
          (abs_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_right haClose (by positivity))
      _ ≤ 2*(Cg*(N^(ξ-1)+N^(ξ-1)))+(K*N^(ξ-1))/ρ := add_le_add le_rfl
        (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hError hρ.le)
      _ = _ := by dsimp only [C]; ring
  have hScale : Measurable (fun y : Fin n → ℝ => a • y) := by fun_prop
  have hAsc : Measurable (ascendingGOEEigenvalue : UpperEntries n → Fin n → ℝ) :=
    (continuous_ascendingGOEEigenvalues n).measurable
  refine ⟨good,hNice,?_,fun y hy => hy⟩
  rw [gaussianMixture_goe_ascending_eq_scaled n hh,map_measureReal_apply hScale hNice.compl,
    map_measureReal_apply hAsc (hScale hNice.compl)]
  exact (measureReal_mono (show ascendingGOEEigenvalue ⁻¹' ((fun y : Fin n → ℝ => a • y) ⁻¹' goodᶜ) ⊆ Gᶜ from
    fun x hx hxG => hx (hFrom x hxG))).trans hFail

end LevyProbe
