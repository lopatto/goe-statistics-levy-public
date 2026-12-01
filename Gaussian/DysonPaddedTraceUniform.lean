module

public import Gaussian.DysonPaddedTraceTrack
public import Gaussian.InterpolationTraceUniformPaired

/-! The local-law event lives on the actual normalized two-center product carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

/-- Every fixed start is tested by its own conditional matrix law. The
same normalized Brownian vector supplies the complete time and label event
on the padded pair, with the enlarged dimension in every exponent. -/
theorem eventually_normalizedTraceTrack_uniformLaw
    {ε q q' D : ℝ} (hε : 0 ≤ ε) (hq : q ≤ q') (hq' : 0 ≤ q') (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}
    (R : DysonPaddedPairWindow P Q T center outer gap d) (e : Bool → ℝ)
    {lo hi : Fin (2*n+1)} (h : lo < hi) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (I : Set ℝ) {S G L F : ℝ} (hS : 0 ≤ S) (hS₁ : S ≤ 1) (hL : 0 ≤ L)
    (good : Set (Ω × DysonPaddedBrownianSamples n)),
    let M := ((2*n+1:ℕ):ℝ)
    let ψ := fun a => affineSpectralPosition u v a
    let J := fun a b => Icc (b*ψ a lo) (b*ψ a hi)
    let X := normalizedStartPair (center:=center) (outer:=outer) (gap:=gap) (d:=d) e
    let d' a ω := affineSpectralPosition (X false ω) (X true ω-X false ω) a
    let μ := fun (ω : Ω × DysonPaddedBrownianSamples n) a =>
      interpolationReferenceMeasure p lo hi (ψ a) (d' a ω)
    (∀ η ∈ I, M⁻¹ ≤ η) → S+(M^16)⁻¹ ≤ normalizedHorizon n T →
    L*(M^k)⁻¹ ≤ (M^3)⁻¹ → q'*(L*(M^k)⁻¹) ≤ (q'-q)*G →
    (∀ t ∈ Icc (lo:ℝ) (hi:ℝ), |v t| ≤ L) →
    (P.prod Q).real goodᶜ ≤ M^(-(D+(k:ℝ)+20)) →
    (∀ ω ∈ good, ∀ i, Real.sqrt M*|X true ω i-X false ω i| ≤ L) →
    (∀ a ∈ Icc (0:ℝ) 1, ψ a lo ≤ -G ∧ G ≤ ψ a hi) →
    (∀ s ∈ Icc (0:ℝ) S, ∀ a ∈ Icc (0:ℝ) 1, ∀ ω ∈ good,
      (gaussianFrom (diagonalEntries (d' a ω)) s).real {y | ∃ E ∈ J a q', ∃ η ∈ I,
        F*M^ε/(M*η) < ‖traceResolvent y E η-
          freeSpectralMeasureStieltjes (μ ω a) s ((E:ℂ)+(η:ℂ)*Complex.I)‖} ≤
          M^(-(D+(k:ℝ)+20))) →
    (P.prod Q).real {ω | ∃ a ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) S,
      ∃ E ∈ J a q, ∃ η ∈ I, let z := (E:ℂ)+(η:ℂ)*Complex.I
      (F+1)*M^ε/(M*η) <
        ‖stieltjesVector (R.normalizedTraceTrack e ω a t) z-freeSpectralMeasureStieltjes (μ ω a) t z‖} ≤ M^(-D) := by
  have hSize : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    omega
  filter_upwards [(hSize.eventually (eventually_interpolationTrace_uniformLaw_of_paired_starts hε hq hq' k)),
    eventually_ge_atTop (1:ℕ)] with n hUniform hn
  intro Ω _ P Q _ _ T center outer gap d R e lo hi h p hp₀ hp₁ u v hu hv I S G L F
    hS hS₁ hL good M ψ J X d' μ hI hR hMesh hMargin hV hStart hInitialSpeed hEnd hNode
  obtain ⟨W,hW,_,hGraph⟩ := R.exists_normalizedTraceTrack_commonBrownian e
  have hM : 2 ≤ M := by
    dsimp [M]
    exact_mod_cast (by omega : 2 ≤ 2*n+1)
  have hM₀ : 0 < M := (by norm_num : (0:ℝ)<2).trans_le hM
  have hσ₁ : Real.sqrt (2/M) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one,by rw [one_pow]; exact (div_le_one hM₀).2 hM⟩
  exact hUniform (X := R.normalizedTraceTrack e) (x₀:=X false) (v₀:=fun ω => X true ω-X false ω)
    hW (Real.sqrt_nonneg (2/M)) hσ₁ h hp₀ hp₁ hu hv I hI hS hS₁ hR hL hMesh hMargin hV
    good hStart hInitialSpeed hGraph (fun a ha t ht => R.hasLaw_normalizedTraceTrack e ha ht) hEnd hNode

end DysonPaddedPairWindow
end LevyProbe
