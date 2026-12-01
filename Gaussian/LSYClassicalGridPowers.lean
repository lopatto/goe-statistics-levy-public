module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt

/-! The two errors in the short-time classical location expansion are microscopic.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

/-- Changing the density used in a flat-grid expansion costs a factor
of the signed offset and two inverse lower-density factors. -/
theorem abs_sub_inverseDensityGrid_le {x q ρ ρ₀ c E D : ℝ} (hc : 0 < c)
    (hρ : c ≤ ρ) (hρ₀ : c ≤ ρ₀) (hSpacing : |x-q/ρ| ≤ E) (hDensity : |ρ-ρ₀| ≤ D) :
    |x-q/ρ₀| ≤ E+(D/c^2)*|q| := by
  have hρp := hc.trans_le hρ
  have hρ₀p := hc.trans_le hρ₀
  have hD : 0 ≤ D := (abs_nonneg _).trans hDensity
  refine (abs_sub_le x (q/ρ) (q/ρ₀)).trans (add_le_add hSpacing ?_)
  calc
    _ = |q| * (|ρ-ρ₀|/(ρ*ρ₀)) := by
      rw [div_sub_div _ _ hρp.ne' hρ₀p.ne',
        show q*ρ₀-ρ*q = -(q*(ρ-ρ₀)) by ring,abs_div,abs_neg,abs_mul,
        abs_of_pos (mul_pos hρp hρ₀p),mul_div_assoc]
    _ ≤ |q| * (D/c^2) := mul_le_mul_of_nonneg_left
      (div_le_div₀ hD hDensity (sq_pos_of_pos hc)
        (by simpa only [pow_two] using mul_le_mul hρ hρ₀ hc.le hρp.le)) (abs_nonneg _)
    _ = _ := mul_comm _ _

/-- `universalityperturbation2`: on the `N^(ω₀/2)` label window of (3.91),
the quadratic rank remainder and the short-time density change are both
at most a constant times the microscopic spacing. -/
theorem lsy_classical_flat_grid_error_le {N s Δ j A B K τ ω₀ ω₁ : ℝ}
    (hN : 1 ≤ N) (hGap : ω₁ < ω₀/2) (hτ : 0 < τ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hΔ₀ : 0 ≤ Δ) (hΔ : Δ ≤ K*N^(ω₁-1)) (hs : τ*N^(ω₀-1) ≤ s)
    (hj : |j| ≤ N^(ω₀/2)) :
    (A/s)*(j/N)^2+(B/s)*Real.log N*Δ*|j/N| ≤
      ((A+B*K/(ω₀/2-ω₁))/τ)/N := by
  let e := ω₀/2-ω₁
  let q := j/N
  have he : 0 < e := sub_pos.mpr hGap
  have hNp := zero_lt_one.trans_le hN
  have hP (a : ℝ) : 0 < N^a := Real.rpow_pos_of_pos hNp a
  have hsBase : 0 < τ*N^(ω₀-1) := mul_pos hτ (hP _)
  have hq : |q| ≤ N^(ω₀/2-1) := by
    dsimp only [q]
    rw [abs_div,abs_of_pos hNp,Real.rpow_sub hNp,Real.rpow_one]
    exact div_le_div_of_nonneg_right hj hNp.le
  have hqSq : q^2 ≤ N^(ω₀-2) := by
    rw [← sq_abs q]
    calc
      _ ≤ (N^(ω₀/2-1))^2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
      _ = _ := by rw [← Real.rpow_mul_natCast hNp.le]; congr 1; push_cast; ring
  have hLog : Real.log N ≤ N^e/e := by
    have h := Real.log_le_sub_one_of_pos (hP e)
    rw [Real.log_rpow hNp] at h
    apply (le_div_iff₀ he).mpr
    linarith only [h]
  have hGrid : (A/s)*q^2 ≤ (A/τ)/N := by
    calc
      _ ≤ (A/(τ*N^(ω₀-1)))*N^(ω₀-2) := mul_le_mul
        (div_le_div_of_nonneg_left hA hsBase hs) hqSq (sq_nonneg _) (by positivity)
      _ = (A/τ)*(N^(ω₀-2)/N^(ω₀-1)) := by field_simp [hτ.ne',(hP (ω₀-1)).ne']
      _ = _ := by
        rw [← Real.rpow_sub hNp,show (ω₀-2)-(ω₀-1) = -1 by ring,Real.rpow_neg_one]
        exact (div_eq_mul_inv _ _).symm
  have hTransient : (B/s)*Real.log N*Δ*|q| ≤ (B*K/e/τ)/N := by
    have hPosLog : 0 ≤ Real.log N := Real.log_nonneg hN
    calc
      _ ≤ (B/(τ*N^(ω₀-1)))*(N^e/e)*(K*N^(ω₁-1))*N^(ω₀/2-1) :=
        mul_le_mul (mul_le_mul (mul_le_mul
          (div_le_div_of_nonneg_left hB hsBase hs) hLog hPosLog (by positivity)) hΔ hΔ₀ (by positivity))
          hq (abs_nonneg _) (by positivity)
      _ = (B*K/e/τ)*((N^e*N^(ω₁-1)*N^(ω₀/2-1))/N^(ω₀-1)) := by
        field_simp [hτ.ne',he.ne',(hP (ω₀-1)).ne']
      _ = _ := by
        rw [← Real.rpow_add hNp,← Real.rpow_add hNp,← Real.rpow_sub hNp,
          show e+(ω₁-1)+(ω₀/2-1)-(ω₀-1) = -1 by dsimp only [e]; ring,
          Real.rpow_neg_one]
        exact (div_eq_mul_inv _ _).symm
  exact (add_le_add hGrid hTransient).trans_eq (by dsimp only [e]; ring)

/-- `universalityperturbation2`: the wider classical grid window of (3.91)
fits in the local mass around the moving center. The squared-gap bound
implies the needed lower bound on the bulk radius directly. -/
theorem eventually_lsy_classical_grid_lt_bulk_mass {ω₀ τ c α : ℝ}
    (hτ : 0 < τ) (hc : 0 < c) (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, ∀ r s : ℝ, 0 < r →
      τ*(n : ℝ)^(ω₀-1) ≤ s → s ≤ r^2 → (n : ℝ)^(ω₀/2-1) < c*(α*r) := by
  let b := (ω₀-1)/2
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall := ((tendsto_rpow_neg_atTop (show 0 < (1/2:ℝ) by norm_num)).comp hCast).eventually_lt_const
    (show 0 < c*α*Real.sqrt τ by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ),hSmall] with n hn hSmall_n
  intro r s hr hsLo hsHi
  let N : ℝ := n
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hτroot : Real.sqrt τ*N^b ≤ r := by
    apply (sq_le_sq₀ (by positivity) hr.le).mp
    rw [mul_pow,Real.sq_sqrt hτ.le,← Real.rpow_mul_natCast hN.le]
    have hb : b*(2:ℕ) = ω₀-1 := by dsimp only [b]; push_cast; ring
    rw [hb]
    exact hsLo.trans hsHi
  calc
    _ = N^(-(1/2))*N^b := by
      rw [← Real.rpow_add hN,show -(1/2)+b = ω₀/2-1 by dsimp only [b]; ring]
    _ < (c*α*Real.sqrt τ)*N^b := mul_lt_mul_of_pos_right hSmall_n (Real.rpow_pos_of_pos hN _)
    _ = (c*α)*(Real.sqrt τ*N^b) := mul_assoc _ _ _
    _ ≤ (c*α)*r := mul_le_mul_of_nonneg_left hτroot (mul_nonneg hc.le hα.le)
    _ = _ := mul_assoc _ _ _

end LevyProbe
