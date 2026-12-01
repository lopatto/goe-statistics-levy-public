module

public import Gaussian.InterpolationTraceEndpointBounds
public import Gaussian.LargeHeightTraceUniform
public import Gaussian.DiagonalCharacteristic
import Gaussian.GOEConditioning

/-! The actual mixed local law above its fixed bulk-height corridor. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- At fixed positive height the scalar Gaussian estimate transfers to the
normalized mixed reference on the same arbitrary-power probability scale. -/
theorem eventually_gaussianFrom_traceResponse_interpolationReference_largeHeight
    {H ε q : ℝ} (hH : 0 < H) (hε : 0 < ε) (k : ℕ) :
    ∃ W > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (D : UpperEntries n) (s A B Y p : ℝ) (lo hi : Fin n) (path : ℝ → ℝ) (b L : ℝ),
        0 ≤ p → p ≤ 1 → lo < hi → Measurable path →
        (∀ i j, i ≠ j → symmetricFill D i j = 0) → 0 < s → s ≤ H^2/2 →
        A ≤ B → B-A ≤ 1 → H ≤ Y → Y ≤ (n : ℝ)^k → 0 ≤ b → 0 ≤ L →
        (∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ), |path x-path y| ≤ L*|x-y|) →
        (∀ i ∈ Icc lo hi, |symmetricFill D i i-path i| ≤ b) →
        b+L ≤ H/2 → 4*(b+L) ≤ H*((n : ℝ)^ε/(n : ℝ)) →
        let d := fun i => symmetricFill D i i
        let μ := interpolationReferenceMeasure p lo hi path d
        (gaussianFrom D s).real {y | ∃ E ∈ Icc A B, ∃ η ∈ Icc H Y,
          W*(n : ℝ)^ε/((n : ℝ)*η) < ‖traceResolvent y E η-
            freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)‖} ≤ (n : ℝ)^(-q) := by
  obtain ⟨W,hW,hEvent⟩ := eventually_gaussianFrom_traceResponse_largeHeight_arbitraryPowerTail
    (q := q) hH hε k
  refine ⟨W+1,by positivity,?_⟩
  filter_upwards [hEvent] with n hEvent
  intro D s A B Y p lo hi path b L hp₀ hp₁ h hPath hDiag hs hTime hAB hWdh hHY hY hb hL hLip hRanks
    hWidth hSize d μ
  let _ : IsProbabilityMeasure (gaussianFrom D s) := gaussianFrom_probability D s
  refine (measureReal_mono ?_).trans (hEvent D s A B Y hDiag hs hTime hAB hWdh hHY hY)
  rintro X ⟨E,hE,η,hη,hErr⟩
  let z := (E : ℂ)+(η : ℂ)*Complex.I
  let m := freeStieltjes D s E η
  have hn : 0 < n := Nat.zero_lt_of_lt lo.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hη₀ : 0 < η := hH.trans_le hη.1
  have hz : z.im = η := by simp [z,Complex.mul_im]
  have hz₀ := hz ▸ hη₀
  have hw : b+L ≤ z.im/2 := by rw [hz]; exact hWidth.trans (div_le_div_of_nonneg_right hη.1 (by norm_num))
  have hs' : s ≤ z.im^2/2 := by
    rw [hz]
    exact hTime.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hH.le hη.1 _) (by norm_num))
  obtain ⟨_,hFixed⟩ := stieltjesVector_diagonal_subordinatePoint hn D hDiag hs.le hη₀
  have hM : stieltjesVector d (z+(s : ℂ)*m) = m := by
    have he : subordinatePoint D s E η = z+(s : ℂ)*m := by unfold subordinatePoint z m; ring
    rwa [he] at hFixed
  have hm : 0 ≤ m.im := (freeStieltjes_isSubordination hn D (E := E) hs.le hη₀).1.le
  have hP := norm_interpolationReference_physicalStieltjes_sub_le_large_height hp₀ hp₁ h hPath d
    hL hLip hb hRanks hz₀ hw hs.le hs' hm hM
  rw [hz] at hP
  have hRate : 4*(b+L)/η^2 ≤ (n : ℝ)^ε/((n : ℝ)*η) := by
    have hh := hSize.trans (mul_le_mul_of_nonneg_right hη.1 (by positivity : 0 ≤ (n : ℝ)^ε/(n : ℝ)))
    rw [div_le_div_iff₀ (sq_pos_of_pos hη₀) (mul_pos hN hη₀)]
    have he : (η*((n : ℝ)^ε/(n : ℝ)))*((n : ℝ)*η) = (n : ℝ)^ε*η^2 := by field_simp [hN.ne'] <;> ring
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq he
  let u := freeSpectralMeasureStieltjes μ s z
  let g := traceResolvent X E η
  have hSplit : ‖g-u‖ ≤ ‖g-m‖+‖m-u‖ := by
    have he : g-u = (g-m)+(m-u) := by ring
    rw [he]
    exact norm_add_le _ _
  have h := hP.trans hRate
  refine ⟨E,hE,η,hη,?_⟩
  change W*(n : ℝ)^ε/((n : ℝ)*η) < ‖g-m‖
  change (W+1)*(n : ℝ)^ε/((n : ℝ)*η) < ‖g-u‖ at hErr
  rw [show (W+1)*(n : ℝ)^ε/((n : ℝ)*η) =
    W*(n : ℝ)^ε/((n : ℝ)*η)+(n : ℝ)^ε/((n : ℝ)*η) by ring] at hErr
  linarith only [hErr,hSplit,h]

end LevyProbe
