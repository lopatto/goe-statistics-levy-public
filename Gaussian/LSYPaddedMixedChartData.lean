module

public import Gaussian.DysonPaddedCentralNormalization
public import Gaussian.DysonPaddedBroadLower
public import Gaussian.AffineSpectralMeasure
public import Gaussian.LSYMixedInterpolationChartData

/-! The exact padded chart has the canonical mixed interpolation profile. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The observed padded initial chart has the same derivative data expected
by the mixed bulk reference, including an open neighborhood of its middle rank. -/
theorem lsy_padded_mixedInterpolationChartData
    {n : ℕ} {lo hi : Fin (2*n+1)} (_h : lo < hi)
    (hMiddle : dysonPaddedMiddle n ∈ Icc lo hi)
    {X Y : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (hX₀ : X (dysonPaddedMiddle n:ℝ) = 0) (hY₀ : Y (dysonPaddedMiddle n:ℝ) = 0)
    {G a t₀ L l B₁ B₂ ρ₀ : ℝ} (hG : 0 < G) (ha : 0 < a)
    (hData : ∀ α ∈ Icc (0:ℝ) 1,
      let ψ := affineSpectralPosition Y (fun x => X x-Y x) α
      let M := ((2*n+1:ℕ):ℝ)
      ψ lo ≤ -(a*G) ∧ a*G ≤ ψ hi ∧
      StrictMonoOn ψ (Icc (lo:ℝ) (hi:ℝ)) ∧
      (∀ x ∈ Icc (lo:ℝ) (hi:ℝ), ∀ y ∈ Icc (lo:ℝ) (hi:ℝ),
        |ψ x-ψ y| ≤ (L/M)*|x-y|) ∧
      deriv ψ (dysonPaddedMiddle n:ℝ) = (M*ρ₀)⁻¹ ∧
      ∀ x ∈ Ioo (lo:ℝ) (hi:ℝ), DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (deriv ψ) x ∧
        DifferentiableAt ℝ (deriv (deriv ψ)) x ∧ deriv ψ x ∈ Icc (l/M) (L/M) ∧
        |deriv (deriv ψ) x| ≤ B₁/(M^2*t₀) ∧
        |deriv (deriv (deriv ψ)) x| ≤ B₂/(M^3*t₀^2)) :
    LSYMixedInterpolationChartData lo hi (dysonPaddedMiddle n)
      (fun α => affineSpectralPosition Y (fun x => X x-Y x) α) t₀ l L B₁ B₂ ρ₀ := by
  let ψ (α : ℝ) := affineSpectralPosition Y (fun x => X x-Y x) α
  have hCenter (α : ℝ) : ψ α (dysonPaddedMiddle n:ℝ) = 0 := by
    simp only [ψ,affineSpectralPosition,hX₀,hY₀,sub_self,mul_zero,add_zero]
  have hα : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hPos : 0 < a*G := mul_pos ha hG
  have hLeft : lo < dysonPaddedMiddle n := by
    apply lt_of_le_of_ne hMiddle.1
    intro he
    have hL : ψ 0 lo ≤ -(a*G) := (hData 0 hα).1
    rw [he,hCenter] at hL
    linarith only [hL,hPos]
  have hRight : dysonPaddedMiddle n < hi := by
    apply lt_of_le_of_ne hMiddle.2
    intro he
    have hU : a*G ≤ ψ 0 hi := (hData 0 hα).2.1
    rw [← he,hCenter] at hU
    linarith only [hU,hPos]
  have hInt : (dysonPaddedMiddle n:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) :=
    ⟨by exact_mod_cast hLeft,by exact_mod_cast hRight⟩
  have hCont : Continuous (fun p : ℝ×ℝ => ψ p.1 p.2) :=
    (hY.comp continuous_snd).add (continuous_fst.mul ((hX.sub hY).comp continuous_snd))
  refine ⟨hCont,?_,?_⟩
  · intro α hα
    obtain ⟨_,_,_,_,hSlope,hProfile⟩ := hData α hα
    refine ⟨hCenter α,?_⟩
    simpa only [hSlope] using ((hProfile _ hInt).1.hasDerivAt)
  · intro α hα
    obtain ⟨_,_,hMono,hLip,_,hProfile⟩ := hData α hα
    exact ⟨hMono,hLip,hProfile⟩

end LevyProbe
