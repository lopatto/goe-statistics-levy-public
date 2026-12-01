module

public import Gaussian.LSYAuxiliaryGOEShiftLaw
public import Gaussian.LSYOriginalShiftProfileIdentification

/-! The auxiliary GOE shift in physical native coordinates of Appendix C.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- The raw auxiliary phase with its exact native semicircle compensation has
the Gaussian characteristic estimate at the Appendix C clock. The mean and
variance are fixed before the choice of any positive power for the mean. -/
theorem eventually_goe_lsyOriginalAuxiliaryShift_gaussian_log_bounds
    {ω₀ ω₁ : ℝ} (hω₀ : ω₀ ≤ 1) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/3)
    {ρ : ℝ≥0} (hρ : 0 < ρ) :
    let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
    let ωℓ := ω₁+3*εa
    let N (n : ℕ) := ((n+1:ℕ):ℝ)
    let M (n : ℕ) := ((2*n+1:ℕ):ℝ)
    let κ (n : ℕ) := dysonPaddedEnergyScale n
    let t₁ (n : ℕ) := (M n)^(ω₁-1)
    let time (n : ℕ) := (t₁ n/κ n).toNNReal
    let cutoff (n : ℕ) := ((M n)^ωℓ*((M n)*(ρ:ℝ))⁻¹/κ n).toNNReal
    let r (n : ℕ) := t₁ n*(M n)^(εa/4)/κ n
    let f (n : ℕ) := goeShiftHeatProfileTest (time n) ρ (cutoff n) (r n)
    let g (n : ℕ) := goeShiftRawHeatProfileTest (time n) ρ (cutoff n) (r n)
    let A (n : ℕ) := ∑ i : Fin (n+1), g n (lsyGOEClassicalLocation i)
    let ζz (n : ℕ) (w : UpperEntries (n+1)) := ∑ i : Fin (n+1),
      (g n (ascendingGOEEigenvalue w i)-g n (lsyGOEClassicalLocation i))
    let m (n : ℕ) := (∫ w, shiftSpectralStatistic (f n) w ∂(goe (n+1)))-A n
    let v (n : ℕ) := goeShiftGaussianVariance (f n)
    (∀ n, cutoff n = ((M n)^ωℓ/(N n*(ρ:ℝ))).toNNReal) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Measurable (ζz n) ∧ c*Real.log (N n) ≤ (v n:ℝ) ∧ (v n:ℝ) ≤ C*Real.log (N n) ∧
      ∀ ξ : ℝ, |ξ| ≤ (N n)^(ω₁/64) →
        ‖charFun ((goe (n+1)).map (ζz n)) ξ-charFun (gaussianReal (m n) (v n)) ξ‖ ≤
          C*(N n)^(-3*ω₁/64)) ∧
    ∀ β : ℝ, 0 < β → ∃ Cβ : ℝ, 0 < Cβ ∧ ∀ᶠ n : ℕ in atTop, |m n| ≤ Cβ*(N n)^β := by
  intro εa ωℓ N M κ t₁ time cutoff r f g A ζz m v
  let q := ω₁/64
  have hq : 0 < q := div_pos hω₁ (by norm_num)
  have hq' : q < 1/128 := by dsimp only [q]; linarith
  have hε : 0 < εa := by dsimp only [εa]; exact lt_min (by positivity) (by linarith)
  have hε' : εa ≤ ω₁/120 := min_le_left _ _
  have hα : 0 < εa/4 := by positivity
  have h64 : 64*q = ω₁ := by dsimp only [q]; ring
  have hSlack : εa/4 < 1-64*q := by rw [h64]; linarith
  have hJump : 64*q < ωℓ := by rw [h64]; dsimp only [ωℓ]; linarith
  have hRate : -3*q = -3*ω₁/64 := by dsimp only [q]; ring
  have hM' (n : ℕ) : ((2*(n+1)-1:ℕ):ℝ) = M n := by
    dsimp only [M]
    exact congrArg (fun j : ℕ => (j:ℝ)) (by omega)
  have hκ (n : ℕ) : N n/M n = κ n := rfl
  have hRadius (n : ℕ) : (M n)^(ω₁+εa/4-1)/κ n = r n := by
    have h := (lsy_nativePadded_shiftProfile_coordinates n hρ ω₁ ωℓ (εa/4)).2.2
    rw [hM' n, show (((n+1:ℕ):ℝ)/M n) = κ n from hκ n] at h
    exact h.symm
  have hCutoff (n : ℕ) : cutoff n = ((M n)^ωℓ/(N n*(ρ:ℝ))).toNNReal := by
    have h := (lsy_nativePadded_shiftProfile_coordinates n hρ ω₁ ωℓ (εa/4)).2.1
    rw [hM' n] at h
    exact h
  have hAll (β : ℝ) (hβ : 0 < β) :
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        Measurable (ζz n) ∧ c*Real.log (N n) ≤ (v n:ℝ) ∧ (v n:ℝ) ≤ C*Real.log (N n) ∧
        |m n| ≤ C*(N n)^β ∧ ∀ ξ : ℝ, |ξ| ≤ (N n)^q →
          ‖charFun ((goe (n+1)).map (ζz n)) ξ-charFun (gaussianReal (m n) (v n)) ξ‖ ≤
            C*(N n)^(-3*ω₁/64) := by
    obtain ⟨c,C,hc,hC,hBound⟩ := eventually_goe_auxiliaryCenteredShift_gaussian_log_bounds
      hq hq' hα hSlack hJump hβ hρ
    refine ⟨c,C,hc,hC,?_⟩
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hBound] with n hn
    dsimp only at hn
    simp only [hM' n,h64,hRate] at hn
    rw [show (M n)^(ω₁+εa/4-1)/(((n+1:ℕ):ℝ)/M n) = r n from hRadius n] at hn
    simpa only [ζz,sum_lsyShift_classicalCompensated_eq_statistic,m,v,A,g,f,time,cutoff,t₁,κ,
      dysonPaddedEnergyScale,N] using hn
  refine ⟨hCutoff,?_,?_⟩
  · obtain ⟨c,C,hc,hC,hBounds⟩ := hAll 1 zero_lt_one
    refine ⟨c,C,hc,hC,?_⟩
    filter_upwards [hBounds] with n hn
    exact ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2⟩
  · intro β hβ
    obtain ⟨_,C,_,hC,hBounds⟩ := hAll β hβ
    exact ⟨C,hC,hBounds.mono fun _ hn => hn.2.2.2.1⟩

end LevyProbe
