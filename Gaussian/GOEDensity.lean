module

public import Gaussian.GOEStart
public import Gaussian.SubordinatePoint

/-! Density comparison in the Gaussian-flow reduction. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace LevyProbe

private theorem traceResolvent_im_div_eq {n : ℕ} (x : UpperEntries n) (u : ℝ) {v : ℝ} (hv : 0 < v) :
    (traceResolvent x u v).im / v = (∑ i, ((eigenvalue x i - u) ^ 2 + v ^ 2)⁻¹) / (n : ℝ) := by
  rw [traceResolvent_im_eq_sum]
  simp only [div_eq_mul_inv, ← Finset.mul_sum]
  calc
    _ = (v * v⁻¹) * ((∑ i, ((eigenvalue x i - u) ^ 2 + v ^ 2)⁻¹) * (n : ℝ)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hv.ne', one_mul]

/-- `universalityperturbation3`: the inverse-square mass decreases with the height. -/
theorem traceResolvent_im_div_antitone {n : ℕ} (x : UpperEntries n) (u : ℝ)
    {v v' : ℝ} (hv : 0 < v) (hv' : v ≤ v') :
    (traceResolvent x u v').im / v' ≤ (traceResolvent x u v).im / v := by
  rw [traceResolvent_im_div_eq x u (hv.trans_le hv'), traceResolvent_im_div_eq x u hv]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply Finset.sum_le_sum
  intro i _
  have hvpos := hv.trans_le hv'
  have hden : 0 < (eigenvalue x i - u) ^ 2 + v ^ 2 := by positivity
  have hden' : 0 < (eigenvalue x i - u) ^ 2 + v' ^ 2 := by positivity
  apply (inv_le_inv₀ hden' hden).2
  exact add_le_add le_rfl (pow_le_pow_left₀ hv.le hv' 2)

/-- `universalityperturbation3`: the characteristic stays inside the trace-law region. -/
theorem subordinatePoint_mem_regularRectangle {n : ℕ} (hn : 0 < n)
    {x : UpperEntries n} {s E η r low high A : ℝ}
    (hs : 0 < s) (hη : 0 < η) (hηs : η ≤ Real.sqrt s) (hlow : 0 < low) (hlowHigh : low ≤ high)
    (hreg : RegularAt x E r low high A) (hshift : Real.sqrt s ≤ r) (hcap : 2 * Real.sqrt s ≤ high)
    (hscaled : low * A ≤ s) :
    InRectangle (Icc (E-r) (E+r)) low high (subordinatePoint x s E η).re (subordinatePoint x s E η).im ∧
      ‖subordinatePoint x s E η - (E : ℂ)‖ ≤ 2 * Real.sqrt s := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let w := subordinatePoint x s E η
  let z := (E : ℂ) + (η : ℂ) * Complex.I
  let m := freeStieltjes x s E η
  have hM := freeStieltjes_isSubordination hn x (E := E) hs.le hη
  have hm : 0 < m.im := hM.1
  have hwi : w.im = η + s * m.im := subordinatePoint_im x s E η
  have hwpos : 0 < w.im := hwi ▸ add_pos hη (mul_pos hs hm)
  have hfree : m = traceResolvent x w.re w.im := by
    dsimp only [m, w]
    rw [subordinatePoint_re, subordinatePoint_im]
    exact hM.2
  have hzIm : z.im = η := by simp [z, Complex.mul_im]
  have hchar : characteristic (eigenvalue x) s w = z := by
    rw [characteristic, ← freeStieltjes_eq_stieltjesVector_subordinatePoint hn x hs.le hη]
    simp only [w, z, subordinatePoint, add_sub_cancel_right]
  have hbranch := mem_closedCharacteristicDomain_of_upper hs hwpos
    (show 0 < (characteristic (eigenvalue x) s w).im by rw [hchar, hzIm]; exact hη)
  have hwz : ‖w - z‖ ≤ Real.sqrt s := by
    rw [← hchar]
    exact norm_sub_characteristic_le_sqrt hs hbranch
  have hwre : w.re ∈ Icc (E - r) (E + r) := by
    have hRe : (w-z).re = w.re-E := by simp [z, Complex.sub_re, Complex.add_re, Complex.mul_re]
    have h := (Complex.abs_re_le_norm (w-z)).trans (hwz.trans hshift)
    rw [hRe] at h
    exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  have hzE : ‖z - (E : ℂ)‖ = η := by
    have hEq : z - (E : ℂ) = (η : ℂ) * Complex.I := by dsimp [z]; ring
    rw [hEq, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hη.le]
  have hwE : ‖w - (E : ℂ)‖ ≤ 2 * Real.sqrt s := by
    have h := norm_add_le (w-z) (z-(E : ℂ))
    rw [sub_add_sub_cancel, hzE] at h
    exact h.trans (by linarith)
  have hwhigh : w.im ≤ high := by
    have hIm : (w - (E : ℂ)).im = w.im := by simp [Complex.sub_im]
    have h := (Complex.abs_im_le_norm (w - (E : ℂ))).trans (hwE.trans hcap)
    rw [hIm, abs_of_pos hwpos] at h
    exact h
  have hwlow : low < w.im := by
    by_contra! h
    have hregular := hreg.2.2 w.re low ⟨hwre, hlow, le_rfl, hlowHigh⟩
    have hmono := traceResolvent_im_div_antitone x w.re hwpos h
    rw [← hfree] at hmono
    have hfrac : m.im / w.im ≤ 1 / s := by
      apply (div_le_div_iff₀ hwpos hs).2
      rw [hwi]
      nlinarith
    have habove : (traceResolvent x w.re low).im ≤ low / s := by
      have hle := (div_le_iff₀ hlow).1 (hmono.trans hfrac)
      simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hle
    have hA := zero_lt_one.trans hreg.1
    have hbelow : low / s ≤ 1 / A := by
      apply (div_le_div_iff₀ hs hA).2
      simpa only [one_mul] using hscaled
    exact (not_lt_of_ge (habove.trans hbelow)) hregular.1
  exact ⟨⟨hwre, hwpos, hwlow.le, hwhigh⟩, hwE⟩

/-- `universalityperturbation3`: a uniform bound for the characteristic persists to the density. -/
theorem abs_freeDensity_sub_le_of_traceGoodStart {n : ℕ} (hn : 0 < n)
    (boundary : SubordinationBoundary) {α E ρ s r low high high' err A B error : ℝ}
    {K : Set ℝ} {x : UpperEntries n}
    (hx : x ∈ traceGoodStarts α K low high err A) (hreg : RegularAt x E r low high' B)
    (hs : 0 < s) (hlow : 0 < low) (hlowHigh : low ≤ high') (hinterval : Icc (E-r) (E+r) ⊆ K)
    (hcaple : high' ≤ high) (hshift : Real.sqrt s ≤ r) (hcap : 2 * Real.sqrt s ≤ high') (hscaled : low * B ≤ s)
    (hlim : ∀ z : ℂ, 0 < z.im → ‖z - (E : ℂ)‖ ≤ 2 * Real.sqrt s →
      |(stieltjes α z).im / Real.pi - ρ| ≤ error) :
    |freeDensity x s E - ρ| ≤ err / Real.pi + error := by
  let _ : NeBot (𝓝[Ioi (0 : ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
  have hboundary := (boundary n x s hn hs).2.2 E
  have ht := (hboundary.sub_const ρ).abs
  apply (isClosed_Iic (a := err / Real.pi + error)).mem_of_tendsto ht
  have hheight : ∀ᶠ η : ℝ in 𝓝[Ioi (0 : ℝ)] 0, η < Real.sqrt s :=
    (eventually_lt_nhds (Real.sqrt_pos.mpr hs)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ)), hheight] with η hη hηs
  let w := subordinatePoint x s E η
  have hηpos : 0 < η := hη
  obtain ⟨hrect, hdist⟩ := subordinatePoint_mem_regularRectangle hn hs hηpos hηs.le hlow hlowHigh
    hreg hshift hcap hscaled
  have hrect' : InRectangle K low high w.re w.im :=
    ⟨hinterval hrect.1, hrect.2.1, hrect.2.2.1, hrect.2.2.2.trans hcaple⟩
  have hw : ((w.re : ℂ) + Complex.I * (w.im : ℂ)) = w := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have htrace := hx.2 w.re w.im hrect'
  rw [hw] at htrace
  have hfree : freeStieltjes x s E η = traceResolvent x w.re w.im := by
    dsimp only [w]
    rw [subordinatePoint_re, subordinatePoint_im]
    exact (freeStieltjes_isSubordination hn x (E := E) hs.le hηpos).2
  rw [← hfree] at htrace
  have him := (Complex.abs_im_le_norm _).trans htrace
  rw [Complex.sub_im] at him
  have himdiv : |(freeStieltjes x s E η).im / Real.pi - (stieltjes α w).im / Real.pi| ≤ err / Real.pi := by
    rw [← sub_div, abs_div, abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right him Real.pi_pos.le
  exact (abs_sub_le _ _ _).trans (add_le_add himdiv (hlim w hrect.2.1 hdist))

end LevyProbe
