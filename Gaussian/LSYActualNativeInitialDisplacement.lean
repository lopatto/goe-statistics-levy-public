module

public import Gaussian.ShortRangeNativeDerivativeEnvelope
public import Gaussian.CanonicalMixedInnerAnchorData
public import Gaussian.DysonRankStartEntries
public import Gaussian.DysonGOEWindowTraceTrack

/-! The true two selected starts are close near the matched classical center.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal unitInterval

namespace LevyProbe

/-- The smoothing clock and the quadratic chart remainder give a
microscopic deterministic difference throughout the original near labels. -/
theorem abs_lsyMatchedChart_endpoints_sub_le_of_source_clock
    {n : ℕ} {lo hi i₀ : Fin n} {ψ : ℝ → ℝ → ℝ} {t₀ l L B₁ B₂ ρ₀ τ ω₀ ωA : ℝ}
    (hChart : LSYMixedInterpolationChartData lo hi i₀ ψ t₀ l L B₁ B₂ ρ₀)
    (hτ : 0 < τ) (hB₁ : 0 ≤ B₁) (hExponent : 2*ωA ≤ ω₀)
    (hClock : τ*(n:ℝ)^(ω₀-1) ≤ t₀)
    (hCenter : (i₀:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ)) {x : ℝ}
    (hx : x ∈ Ioo (lo:ℝ) (hi:ℝ)) (hNear : |x-(i₀:ℝ)| ≤ (n:ℝ)^ωA) :
    |ψ 1 x-ψ 0 x| ≤ (2*B₁/τ)/(n:ℝ) := by
  let N := (n:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i₀.isLt)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt i₀.isLt)
  have ht₀ : 0 < t₀ := (mul_pos hτ (Real.rpow_pos_of_pos hN _)).trans_le hClock
  have hDen : τ*N^ω₀ ≤ N*t₀ := by
    have h := mul_le_mul_of_nonneg_left hClock hN.le
    refine le_trans (le_of_eq ?_) h
    rw [Real.rpow_sub hN,Real.rpow_one]
    field_simp
  have hPower : (N^ωA)^2 ≤ N^ω₀ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hN.le]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num; linarith only [hExponent])
  have hNum : |x-(i₀:ℝ)|^2 ≤ N^ω₀ :=
    (pow_le_pow_left₀ (abs_nonneg _) hNear 2).trans hPower
  have hDiv : N^ω₀/(N*t₀) ≤ 1/τ := (div_le_div_iff₀ (mul_pos hN ht₀) hτ).mpr
    (by simpa only [one_mul,mul_comm (N^ω₀) τ] using hDen)
  refine (abs_lsyMatchedChart_endpoints_sub_le hChart ht₀ hB₁ hCenter hx).trans ?_
  calc
    _ ≤ (2*B₁/(N^2*t₀))*N^ω₀ := mul_le_mul_of_nonneg_left hNum (by positivity)
    _ = (2*B₁/N)*(N^ω₀/(N*t₀)) := by ring
    _ ≤ (2*B₁/N)*(1/τ) := mul_le_mul_of_nonneg_left hDiv (by positivity)
    _ = _ := by ring

/-- At time zero on the same selected A.8 good event, the two endpoint
eigenvalue arrays have the source microscopic difference in the near band
and the polynomial global bound. -/
theorem ae_lsy_nativeSelected_initialDisplacements
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (u : UpperEntries n) (t₀ : ℝ≥0)
    {R : ℝ≥0} (H : Ω → DysonWindowPath n R)
    (S : (Fin n → ℝ) × DysonWindowPath n R → DysonWindowPath n R)
    (lo hi i₀ il iu : Fin n) {A C₀ ξ τ ω₀ ωA ρ₀ l L B₁ B₂ r T p : ℝ}
    (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hB₁ : 0 ≤ B₁)
    (hExponent : 2*ωA ≤ ω₀) (hClock : τ*(n:ℝ)^(ω₀-1) ≤ (t₀:ℝ))
    (hNear : ∀ i : Fin n, |(i:ℝ)-(i₀:ℝ)| ≤ (n:ℝ)^ωA → i ∈ Icc il iu)
    (ψ : ℝ → ℝ → ℝ) (hSmooth : LSYMixedInterpolationChartData lo hi i₀ ψ (t₀:ℝ) l L B₁ B₂ ρ₀)
    (common : Set (Ω × UpperEntries n)) (hCommon : MeasurableSet common) :
    let A₀ := Ω × UpperEntries n
    let Q := P.prod (goe n)
    let N := (n:ℝ)
    let x₀ := matrixBrownianShiftedEigenvalues B u t₀ 0
    let z (w : A₀) (α : I) := dysonGOEInterpolatedStart x₀ α.val w
    let track := dysonGOEWindowTraceTrack x₀ H S
    let rank (i : Fin n) := ((i:ℝ)+p)/N
    let D₀ (w : A₀) (i : Fin n) := x₀ w.1 i-ascendingGOEEigenvalue w.2 i
    (∀ᵐ w ∂Q, ∀ α : I, ((z w α,H w.1),S (z w α,H w.1)) ∈
      dysonWindowSolutionGraph n (NNReal.coe_nonneg R)) →
    (∀ w ∈ common, ∀ α : I, ∀ i, |z w α i| ≤ C₀*(N^A+1)) →
    ∀ (μ : A₀ × I → Measure ℝ) (hμ : ∀ s, IsProbabilityMeasure (μ s)),
    (∀ w ∈ common, ∀ α : I, ∀ i ∈ Icc il iu,
      let _ := hμ (w,α)
      let γ := classicalSpectralLocation
        (fun e => (freeSpectralMeasureLaw (μ (w,α)) 0).real (Iic e)) (rank i)
      (i:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) ∧
      CanonicalMixedInnerAnchorData (μ (w,α)) 0 r T (rank i) (ψ α.val i) ∧
      |track w α.val 0 i-γ| ≤ N^ξ/N) →
    ∀ᵐ w ∂(Q.restrict common),
      (∀ i : Fin n, |(i:ℝ)-(i₀:ℝ)| ≤ N^ωA → |D₀ w i| ≤ (2+2*B₁/τ)*N^ξ/N) ∧
      ∀ i : Fin n, |D₀ w i| ≤ 4*C₀*N^A := by
  intro A₀ Q N x₀ z track rank D₀ hGraph hCap μ hμ hFrame
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i₀.isLt)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt i₀.isLt)
  have hPξ : 1 ≤ N^ξ := Real.one_le_rpow hN₁ hξ
  have hPA : 1 ≤ N^A := Real.one_le_rpow hN₁ hA
  have hCenterBand : i₀ ∈ Icc il iu :=
    hNear i₀ (by rw [sub_self,abs_zero]; positivity)
  filter_upwards [ae_mono Measure.restrict_le_self hGraph,ae_restrict_mem hCommon] with w hw hGood
  have hz0 : z w 0 = ascendingGOEEigenvalue w.2 := by
    rw [show z w 0 = dysonGOEInterpolatedStart x₀ 0 w from rfl,
      dysonGOEInterpolatedStart_eq_affine]
    funext i
    simp [affineSpectralPosition]
  have hz1 : z w 1 = x₀ w.1 := by
    rw [show z w 1 = dysonGOEInterpolatedStart x₀ 1 w from rfl,
      dysonGOEInterpolatedStart_eq_affine]
    funext i
    simp [affineSpectralPosition]
  have hInit (α : I) (i : Fin n) (hi : i ∈ Icc il iu) :
      |z w α i-ψ α.val i| ≤ N^ξ/N := by
    let _ : IsProbabilityMeasure (μ (w,α)) := hμ (w,α)
    obtain ⟨_,hAnchor,hRig⟩ := hFrame w hGood α i hi
    have hStart : track w α.val 0 = z w α := (hw α).1
    rwa [hStart,hAnchor.start] at hRig
  have hDist (i : Fin n) : |D₀ w i| ≤ |z w 1 i|+|z w 0 i| := by
    rw [hz1,hz0]
    simpa only [D₀,sub_zero,zero_sub,abs_neg] using
      abs_sub_le (x₀ w.1 i) 0 (ascendingGOEEigenvalue w.2 i)
  refine ⟨?_,?_⟩
  · intro i hi
    have hMem := hNear i hi
    have hL := hInit 1 i hMem
    have hR := hInit 0 i hMem
    have hChart := abs_lsyMatchedChart_endpoints_sub_le_of_source_clock hSmooth hτ hB₁ hExponent hClock
      (hFrame w hGood 0 i₀ hCenterBand).1 (hFrame w hGood 0 i hMem).1 hi
    change |z w 1 i-ψ 1 i| ≤ _ at hL
    change |z w 0 i-ψ 0 i| ≤ _ at hR
    change |x₀ w.1 i-ascendingGOEEigenvalue w.2 i| ≤ _
    rw [← hz1,← hz0]
    have hTri := (abs_sub_le (z w 1 i) (ψ 1 i) (z w 0 i)).trans
      (add_le_add le_rfl (abs_sub_le (ψ 1 i) (ψ 0 i) (z w 0 i)))
    rw [abs_sub_comm (ψ 0 i) (z w 0 i)] at hTri
    apply hTri.trans
    have hTaylor : (2*B₁/τ)/N ≤ ((2*B₁/τ)*N^ξ)/N := div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity : 0 ≤ 2*B₁/τ) hPξ) hN.le
    have h := add_le_add hL (add_le_add (hChart.trans hTaylor) hR)
    exact h.trans_eq (by ring)
  · intro i
    exact (hDist i).trans ((add_le_add (hCap w hGood 1 i) (hCap w hGood 0 i)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hPA hC₀]))

end LevyProbe
