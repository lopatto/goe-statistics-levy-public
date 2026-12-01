module

public import Gaussian.ActualInterpolationPoleMoments
public import Gaussian.AffineInterpolationCenter
public import Gaussian.LSYMixedInterpolationChartData

/-! Second poles weighted by the actual endpoint displacement. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The same original smooth chart that controls the unweighted pole also
controls the displacement-weighted second pole, uniformly at arbitrarily
small positive internal height. The constant is independent of dimension. -/
theorem exists_interpolation_center_weightedPole_bound {l L B₁ B₂ U : ℝ}
    (hl : 0 < l) (hU : 0 ≤ U) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi i₀ : Fin n}
      (h : lo < hi) {ψ : ℝ → ℝ → ℝ} {t₀ ρ₀ : ℝ}
      (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ 1)
      (hChart : LSYMixedInterpolationChartData lo hi i₀ ψ t₀ l L B₁ B₂ ρ₀)
      (d : Fin n → ℝ) {V : ℝ} (hV : 1 ≤ V)
      (hVChart : ∀ x ∈ Icc (lo:ℝ) (hi:ℝ), |ψ 1 x-ψ 0 x| ≤ V)
      (hVParticle : ∀ i, |d i| ≤ V) (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
      (z : Fin n → ℝ) (w : ℂ) (hw : 0 < w.im),
      Icc (w.re-t₀) (w.re+t₀) ⊆ Ioo (ψ α lo) (ψ α hi) →
      (∀ i : Fin n, i ∉ Icc lo hi → z i ∉ Icc (w.re-t₀) (w.re+t₀)) →
      (spectralMeasureStieltjes (interpolationReferenceMeasure p lo hi (ψ α) z)
        ⟨w.re,t₀⟩).im ≤ U →
      let χ := interpolationExtendedPath lo hi (fun x => ψ 1 x-ψ 0 x) d
      let transport := interpolationExtendedPath lo hi (ψ α) z
      ‖∫ x, (χ x:ℂ)*(spectralCauchyKernel w (transport x))^2
        ∂(interpolationBaseLabelMeasure p lo hi)‖ ≤ K*V/t₀ := by
  let a₀ := l⁻¹
  let a₁ := B₁/l^3+l⁻¹*((2*L)/l)
  let a₂ := (3*B₁^2+L*B₂)/l^5+2*(B₁/l^3)*((2*L)/l)+l⁻¹*(((2*B₁)*L+(2*L)*B₁)/l^3)
  let P := (Real.pi+6)*max 0 (max a₀ (max a₁ a₂))
  let K := P+2*U
  have hP : 0 ≤ P := mul_nonneg (by positivity) (le_max_left _ _)
  refine ⟨K,by unfold K; positivity,?_⟩
  intro n p hp₀ hp₁ lo hi i₀ h ψ t₀ ρ₀ ht₀ ht₁ hChart d V hV hVChart hVParticle
    α hα z w hw hCore hOuter hAnchor χ transport
  let N := (n:ℝ)
  let scale := N^2*t₀
  let s := fun x => ψ 1 x-ψ 0 x
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt lo.isLt)
  have hs : 0 < scale := by unfold scale; positivity
  have hV₀ : 0 ≤ V := zero_le_one.trans hV
  have hCont (a : ℝ) : Continuous (ψ a) :=
    hChart.jointContinuous.comp (continuous_const.prodMk continuous_id)
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hD₁ (x : ℝ) (hx : x ∈ Ioo (lo:ℝ) (hi:ℝ)) :
      deriv s x = deriv (ψ 1) x-deriv (ψ 0) x :=
    deriv_fun_sub ((hChart.chart 1 h1).2.2 x hx).1 ((hChart.chart 0 h0).2.2 x hx).1
  have hWt (x : ℝ) (hx : x ∈ Ioo (lo:ℝ) (hi:ℝ)) :
      DifferentiableAt ℝ s x ∧ DifferentiableAt ℝ (deriv s) x ∧ |s x| ≤ V ∧
      |deriv s x| ≤ ((2*L)*V)/N ∧ |deriv (deriv s) x| ≤ ((2*B₁)*V)/scale := by
    have hA := (hChart.chart 1 h1).2.2 x hx
    have hB := (hChart.chart 0 h0).2.2 x hx
    have hEq : deriv s =ᶠ[nhds x] fun y => deriv (ψ 1) y-deriv (ψ 0) y :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) hD₁
    have hDerOne (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
        |deriv (ψ a) x| ≤ L/N := by
      have hSlope := ((hChart.chart a ha).2.2 x hx).2.2.2.1
      exact (abs_of_nonneg ((div_pos hl hN).le.trans hSlope.1)).symm ▸ hSlope.2
    have hL₀ : 0 ≤ 2*L := by
      have hSlope : 0 < deriv (ψ 1) x :=
        (div_pos hl hN).trans_le hA.2.2.2.1.1
      have hUpp : 0 < L/N := hSlope.trans_le hA.2.2.2.1.2
      have hLP : 0 < L := (div_pos_iff_of_pos_right hN).mp hUpp
      positivity
    have hB₁₀ : 0 ≤ 2*B₁ := by
      have hBpos : 0 ≤ B₁/scale := (abs_nonneg _).trans hA.2.2.2.2.1
      have hBnon : 0 ≤ B₁ := le_of_not_gt fun hneg => (div_neg_of_neg_of_pos hneg hs).not_ge hBpos
      positivity
    refine ⟨hA.1.sub hB.1,(hA.2.1.sub hB.2.1).congr_of_eventuallyEq hEq,
      hVChart x (Ioo_subset_Icc_self hx),?_,?_⟩
    · rw [hD₁ x hx]
      calc
        _ ≤ |deriv (ψ 1) x|+|deriv (ψ 0) x| := by
          simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (deriv (ψ 1) x) 0 (deriv (ψ 0) x)
        _ ≤ L/N+L/N := add_le_add (hDerOne 1 h1) (hDerOne 0 h0)
        _ = (2*L)/N := by ring
        _ ≤ ((2*L)*V)/N := div_le_div_of_nonneg_right (le_mul_of_one_le_right hL₀ hV) hN.le
    · rw [hEq.deriv_eq,deriv_fun_sub hA.2.1 hB.2.1]
      calc
        _ ≤ |deriv (deriv (ψ 1)) x|+|deriv (deriv (ψ 0)) x| := by
          simpa only [sub_zero,zero_sub,abs_neg] using
            abs_sub_le (deriv (deriv (ψ 1)) x) 0 (deriv (deriv (ψ 0)) x)
        _ ≤ B₁/scale+B₁/scale := add_le_add hA.2.2.2.2.1 hB.2.2.2.2.1
        _ = (2*B₁)/scale := by ring
        _ ≤ ((2*B₁)*V)/scale := div_le_div_of_nonneg_right (le_mul_of_one_le_right hB₁₀ hV) hs.le
  have hTransport : Measurable transport := measurable_interpolationExtendedPath lo hi (hCont α).measurable z
  have hχ : Measurable χ := measurable_interpolationExtendedPath lo hi
    ((hCont 1).sub (hCont 0)).measurable d
  have hW : ∀ᵐ x ∂(interpolationBaseLabelMeasure p lo hi), |χ x| ≤ V :=
    ae_of_all _ (abs_interpolationExtendedPath_le lo hi s d hV₀ hVChart hVParticle)
  obtain ⟨A,_,hB,hA⟩ := norm_interpolationBaseLabelMeasure_weightedSquaredResolvent_le_of_label_derivatives
    hp₀ hp₁ h hTransport hχ (hCont α).continuousOn (hChart.chart α hα).1
    (fun x hx => interpolationExtendedPath_of_mem (ψ α) z hx) ht₀ ht₁ hl hV₀
    (hChart.chart α hα).2.2 (interpolationExtendedPath_weight_derivativeData (d := d) hWt) hW
  have hAnchor' : (spectralMeasureStieltjes ((interpolationBaseLabelMeasure p lo hi).map transport)
      ⟨w.re,t₀⟩).im ≤ U := by
    rw [show (interpolationBaseLabelMeasure p lo hi).map transport = _ from
      map_interpolationBaseLabelMeasure hp₀ hp₁ h.le (hCont α).measurable z]
    exact hAnchor
  have hOuter' (i : Fin n) (hi : i ∉ Icc lo hi) :
      transport i ∉ Icc (w.re-t₀) (w.re+t₀) := by
    rw [show transport i = z i from interpolationExtendedPath_rank_of_notMem _ _ hi]
    exact hOuter i hi
  have hBound := hB w U hw hCore hOuter' hAnchor'
  have hAV : A = P*V := by
    have hOne : B₁/l^3*V+l⁻¹*(2*L*V/l) = a₁*V := by unfold a₁; ring
    have hTwo : (3*B₁^2+L*B₂)/l^5*V+2*(B₁/l^3)*(2*L*V/l)+
        l⁻¹*((2*B₁*V*L+2*L*V*B₁)/l^3) = a₂*V := by unfold a₂; ring
    rw [hA,hOne,hTwo]
    unfold P a₀
    rw [mul_assoc (Real.pi+6),max_mul_of_nonneg _ _ hV₀,max_mul_of_nonneg _ _ hV₀,
      max_mul_of_nonneg _ _ hV₀,zero_mul]
  exact hBound.trans_eq (by rw [hAV]; unfold K; ring)

end LevyProbe
