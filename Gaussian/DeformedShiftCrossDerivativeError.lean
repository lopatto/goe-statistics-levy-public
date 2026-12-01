module

public import Gaussian.ShiftDividedDifferenceLocalError
public import Gaussian.ShiftDividedDifferenceClippedRadius

/-! The local-law replacement of the exact two-height cavity trace in LSY (6.96). -/

@[expose] public section

noncomputable section

namespace LevyProbe

private theorem crossSquareTrace_sub_freeDividedDerivative_eq_discrepancy_deriv
    {n : ℕ} (u w : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 < t)
    {z q : ℂ} (hz : z.im ≠ 0) (hq : q.im ≠ 0) (hne : z ≠ q) :
    let m (v : ℂ) := normalizedMinorResolventTrace w i v.re v.im
    let M := deformedFreeStieltjesComplex u t
    let F (v : ℂ) := m v-M v
    (minorResolvent w i z.re z.im*(minorResolvent w i q.re q.im*minorResolvent w i q.re q.im)).trace/(n : ℂ)-
      deriv (fun v => (M z-M v)/(z-v)) q = deriv (fun v => (F z-F v)/(z-v)) q := by
  intro m M F
  let L (v : ℂ) := (M z-M v)/(z-v)
  have hn := Nat.zero_lt_of_lt i.isLt
  have hL : DifferentiableAt ℂ L q :=
    ((differentiableAt_deformedFreeStieltjesComplex hn u ht hq).const_sub _).div
      (differentiableAt_id.const_sub _) (sub_ne_zero.mpr hne)
  have hMinor := hasDerivAt_minorResolvent_dividedDifference w i hz hq hne
  have hD := hMinor.sub hL.hasDerivAt
  have he : (fun v => (m z-m v)/(z-v))-L = fun v => (F z-F v)/(z-v) := by
    funext v
    change (m z-m v)/(z-v)-(M z-M v)/(z-v) = _
    rw [← sub_div]
    congr 1
    simp only [F]
    ring
  change HasDerivAt ((fun v => (m z-m v)/(z-v))-L) _ q at hD
  rw [he] at hD
  exact hD.deriv.symm

/-- The cavity product with a squared response is approximated by the free
convolution divided-difference derivative at the scale used in (6.96). -/
theorem norm_normalizedMinorCrossSquareTrace_sub_freeDividedDerivative_le
    {n : ℕ} (u w : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 < t)
    {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z')
    {K : ℝ} (hK : 0 ≤ K)
    (hLocalEnd : ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|))
    (hLocalDisk : ∀ v ∈ Metric.closedBall z' (|z'.im|/2),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    ‖(minorResolvent w i z.re z.im*(minorResolvent w i z'.re z'.im*minorResolvent w i z'.re z'.im)).trace/(n : ℂ)-
      deriv (fun v => (deformedFreeStieltjesComplex u t z-deformedFreeStieltjesComplex u t v)/(z-v)) z'‖ ≤
      80*K/((n : ℝ)*|z.im| * |z'.im|^2) := by
  let m (v : ℂ) := normalizedMinorResolventTrace w i v.re v.im
  let M := deformedFreeStieltjesComplex u t
  let F (v : ℂ) := m v-M v
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hF (v : ℂ) (hv : v.im ≠ 0) : DifferentiableAt ℂ F v :=
    (hasDerivAt_normalizedMinorResolventTrace_complex w i hv).differentiableAt.sub
      (differentiableAt_deformedFreeStieltjesComplex hn u ht hv)
  have hLoc (v : ℂ) (hv : v ∈ Metric.closedBall z' (|z'.im|/2)) : ‖F v‖ ≤ (K/(n : ℝ))/|v.im| := by
    rw [div_div]
    exact hLocalDisk v hv
  have hLocZ : ‖F z‖ ≤ (K/(n : ℝ))/|z.im| := by rw [div_div]; exact hLocalEnd
  have hRate := norm_deriv_dividedDifference_le_of_local_height_bound hz hz' hne hF
    (div_nonneg hK hN.le) hLocZ hLoc
  rw [crossSquareTrace_sub_freeDividedDerivative_eq_discrepancy_deriv u w i ht hz hz' hne]
  refine hRate.trans_eq ?_
  field_simp [hN.ne',(abs_pos.mpr hz).ne',(abs_pos.mpr hz').ne']

/-- The true two-height square trace uses the available clipped
horizontal radius, keeping the reciprocal square of that radius. -/
theorem norm_normalizedMinorCrossSquareTrace_sub_freeDividedDerivative_le_of_radius
    {n : ℕ} (u w : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 < t)
    {z q : ℂ} (hz : z.im ≠ 0) (hq : q.im ≠ 0) (hne : z ≠ q)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hRb : R ≤ |q.im|/2)
    (hLocalEnd : ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|))
    (hLocalDisk : ∀ v ∈ Metric.closedBall q R,
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    ‖(minorResolvent w i z.re z.im*(minorResolvent w i q.re q.im*minorResolvent w i q.re q.im)).trace/(n : ℂ)-
      deriv (fun v => (deformedFreeStieltjesComplex u t z-deformedFreeStieltjesComplex u t v)/(z-v)) q‖ ≤
      32*K/((n : ℝ)*|z.im| *R^2) := by
  let F (v : ℂ) := normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hF (v : ℂ) (hv : v.im ≠ 0) : DifferentiableAt ℂ F v :=
    (hasDerivAt_normalizedMinorResolventTrace_complex w i hv).differentiableAt.sub
      (differentiableAt_deformedFreeStieltjesComplex hn u ht hv)
  have hLoc (v : ℂ) (hv : v ∈ Metric.closedBall q R) : ‖F v‖ ≤ (K/(n : ℝ))/|v.im| := by
    rw [div_div]
    exact hLocalDisk v hv
  have hLocZ : ‖F z‖ ≤ (K/(n : ℝ))/|z.im| := by rw [div_div]; exact hLocalEnd
  have hRate := (norm_value_deriv_shiftDividedDifference_le_of_clipped_radius hz hne hF hR hRb
    (div_nonneg hK hN.le) hLocZ hLoc).2
  rw [crossSquareTrace_sub_freeDividedDerivative_eq_discrepancy_deriv u w i ht hz hq hne]
  refine hRate.trans_eq ?_
  field_simp [hN.ne',(abs_pos.mpr hz).ne',hR.ne']

end LevyProbe
