module

public import Gaussian.GOEHermiteUpperModeKernel
public import Gaussian.GOEHermiteLeftModeMass
public import Gaussian.GOEHermiteRightModeMass
import Gaussian.GOEDyadicSquareEnvelope
public import Gaussian.GOEGUECountVariance
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-! Logarithmic GUE count variance at cuts approaching the Hermite turning edge. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set TauCeti
open scoped BigOperators

namespace LevyProbe

private abbrev planeVolume : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

/-- Translation of both coordinates preserves product Lebesgue measure. -/
theorem measurePreserving_plane_add_diagonal (a : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1 + a, z.2 + a))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  let f (x : ℝ) := x + a
  have h := measurePreserving_add_right (volume : Measure ℝ) a
  refine ⟨(h.measurable.comp measurable_fst).prodMk (h.measurable.comp measurable_snd), ?_⟩
  change planeVolume.map (Prod.map f f) = planeVolume
  rw [← Measure.map_prod_map volume volume h.measurable h.measurable, h.map_eq]

private theorem integral_hermiteFunction_square_eq_one (n : ℕ) :
    (∫ x, hermiteFunction n x ^ 2) = 1 := by
  simp [pow_two, integral_hermiteFunction_mul_hermiteFunction]

/-- A quarter-radius separation gives a product of normalized mode squares. -/
theorem hermiteProjectionKernel_sq_le_far_quarter {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hxy : Real.sqrt (n : ℝ) / 4 ≤ |x - y|) :
    hermiteProjectionKernel n x y ^ 2 ≤
      16 * (hermiteFunction n x ^ 2 * hermiteFunction (n - 1) y ^ 2 +
        hermiteFunction (n - 1) x ^ 2 * hermiteFunction n y ^ 2) := by
  let A := hermiteFunction n x * hermiteFunction (n - 1) y
  let B := hermiteFunction (n - 1) x * hermiteFunction n y
  let K := hermiteProjectionKernel n x y
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD : (n : ℝ) / 16 ≤ (x - y) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt (n : ℝ) / 4) hxy 2
    rwa [div_pow, Real.sq_sqrt hN.le, sq_abs, show (4 : ℝ) ^ 2 = 16 by norm_num] at h
  have hSq : (x - y) ^ 2 * K ^ 2 = ((n : ℝ) / 2) * (A - B) ^ 2 := by
    have h := congrArg (fun z : ℝ => z ^ 2) (sub_mul_hermiteProjection_eq_boundary n x y)
    simpa only [mul_pow, Real.sq_sqrt (show 0 ≤ (n : ℝ) / 2 by positivity), A, B, K,
      hermiteProjectionKernel] using h
  have hAB : (A - B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by nlinarith only [sq_nonneg (A + B)]
  change K ^ 2 ≤ 16 * _
  rw [← mul_pow, ← mul_pow]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) / 16 by positivity)
  calc
    _ ≤ (x - y) ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_right hD (sq_nonneg _)
    _ = ((n : ℝ) / 2) * (A - B) ^ 2 := hSq
    _ ≤ ((n : ℝ) / 2) * (2 * (A ^ 2 + B ^ 2)) := mul_le_mul_of_nonneg_left hAB (by positivity)
    _ = _ := by unfold A B; ring

/-- Integrable unweighted products that majorize the separated cross-kernel terms. -/
def hermiteUnweightedEdgeEnvelope (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  16 * (hermiteFunction n z.1 ^ 2 * hermiteFunction (n - 1) z.2 ^ 2 +
    hermiteFunction (n - 1) z.1 ^ 2 * hermiteFunction n z.2 ^ 2) +
      hermiteFunction n z.1 ^ 2 * hermiteFunction n z.2 ^ 2

theorem integrable_hermiteUnweightedEdgeEnvelope (n : ℕ) :
    Integrable (hermiteUnweightedEdgeEnvelope n) ((volume : Measure ℝ).prod volume) := by
  let F := integrable_hermiteFunction_square n
  let G := integrable_hermiteFunction_square (n - 1)
  exact (((F.mul_prod G).add (G.mul_prod F)).const_mul 16).add (F.mul_prod F)

theorem integral_hermiteUnweightedEdgeEnvelope (n : ℕ) :
    (∫ z, hermiteUnweightedEdgeEnvelope n z ∂((volume : Measure ℝ).prod volume)) = 33 := by
  let f (x : ℝ) := hermiteFunction n x ^ 2
  let g (x : ℝ) := hermiteFunction (n - 1) x ^ 2
  have hF : Integrable f := integrable_hermiteFunction_square n
  have hG : Integrable g := integrable_hermiteFunction_square (n - 1)
  change (∫ z : ℝ × ℝ, 16 * (f z.1 * g z.2 + g z.1 * f z.2) + f z.1 * f z.2 ∂planeVolume) = 33
  have hSum : Integrable (fun z : ℝ × ℝ => f z.1 * g z.2 + g z.1 * f z.2) planeVolume :=
    (hF.mul_prod hG).add (hG.mul_prod hF)
  rw [integral_add (hSum.const_mul 16) (hF.mul_prod hF),
    integral_const_mul, integral_add (hF.mul_prod hG) (hG.mul_prod hF),
    integral_prod_mul f g, integral_prod_mul g f, integral_prod_mul f f]
  norm_num [f, g, integral_hermiteFunction_square_eq_one]

set_option maxHeartbeats 650000 in
/-- The unitary count variance is logarithmic for every noncentral cut whose
oscillator potential is above a fixed multiple of the turning scale. -/
theorem exists_trace_hermiteRestrictionGram_Iio_edge_variance_le : ∃ C ≥ 0,
    ∀ n : ℕ, 4 ≤ n → ∀ a : ℝ, let T := 2 * (n : ℝ) + 1
    Real.sqrt T / 4 ≤ a → 4 * T ^ (1 / 3 : ℝ) ≤ hermiteModePotential n a →
      let A := hermiteRestrictionGram n (Iio a)
      (A * (1 - A)).trace ≤ C * (1 + (Nat.log 2 (2 * n + 1) : ℝ)) := by
  obtain ⟨B, hB, hNear⟩ := exists_hermiteProjectionKernel_near_cut_bounds
  obtain ⟨C, hC, hLeft⟩ := exists_integrals_hermiteFunction_left_modeMass_le
  obtain ⟨D, hD, hRight⟩ := exists_integral_hermiteFunction_right_modeMass_le
  refine ⟨5 * B + 33 + 8 * C * D, by positivity, ?_⟩
  intro n hn a T ha hg A
  let L := Real.sqrt T
  let g := hermiteModePotential n a
  let R := Real.sqrt g
  let d := g / (8 * L)
  let u := R⁻¹
  let m := Nat.log 2 (2 * n + 1) + 1
  have hn' : 0 < n := by omega
  have hT : 0 < T := by unfold T; positivity
  have hL : 0 < L := Real.sqrt_pos.mpr hT
  have ha₀ : 0 ≤ a := (by positivity : 0 ≤ L / 4).trans ha
  have hQ : 0 < T ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hT _
  have hg' : 0 < g := (by positivity : 0 < 4 * T ^ (1 / 3 : ℝ)).trans_le hg
  have hgQ : T ^ (1 / 3 : ℝ) ≤ g := by linarith only [hg, hQ]
  have hgT : g ≤ T := by change T - a ^ 2 ≤ T; linarith only [sq_nonneg a]
  have hR : 0 < R := Real.sqrt_pos.mpr hg'
  have hRsq : R ^ 2 = g := Real.sq_sqrt hg'.le
  have hd : 0 < d := by unfold d; positivity
  have hu : 0 < u := inv_pos.mpr hR
  have hWidth : 2 * d ≤ (2 : ℝ) ^ m * u := by
    have hPowNat : 2 * n + 1 ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * n + 1)).le
    have hPow : T ≤ (2 : ℝ) ^ m := by unfold T; exact_mod_cast hPowNat
    have hRle : R ≤ L := Real.sqrt_le_sqrt hgT
    change 2 * d ≤ (2 : ℝ) ^ m * R⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ hR]
    calc
      _ ≤ (2 * d) * L := mul_le_mul_of_nonneg_left hRle (by positivity)
      _ = g / 4 := by unfold d; field_simp [hL.ne']; norm_num
      _ ≤ T := by linarith only [hgT, hg']
      _ ≤ _ := hPow
  let shift := (Homeomorph.addRight ((-a, -a) : ℝ × ℝ)).toMeasurableEquiv
  have hShift : MeasurePreserving shift planeVolume planeVolume := measurePreserving_plane_add_diagonal (-a)
  let E := oppositeSquareEnvelope B u m ∘ shift
  let J := hermiteUnweightedEdgeEnvelope n
  let l (x : ℝ) := d + a - x
  let F (x : ℝ) := hermiteFunction n x ^ 2
  let G (x : ℝ) := deriv (hermiteFunction n) x ^ 2
  let LF := (Icc 0 a).indicator fun x => F x / l x ^ 2
  let LG := (Icc 0 a).indicator fun x => G x / l x ^ 2
  let RF := (Ici a).indicator F
  let RG := (Ici a).indicator G
  let W (z : ℝ × ℝ) := 4 * (LF z.1 * RG z.2 + LG z.1 * RF z.2)
  have hEInt : Integrable E planeVolume := (hShift.integrable_comp_emb shift.measurableEmbedding).mpr
    (integrable_oppositeSquareEnvelope B hu m)
  have hJInt := integrable_hermiteUnweightedEdgeEnvelope n
  have hF : Integrable F := integrable_hermiteFunction_square n
  have hG : Integrable G := integrable_hermiteFunction_deriv_sq n
  have hDen : Continuous (fun x => l x ^ 2) := by unfold l; fun_prop
  have hNe (x : ℝ) (hx : x ∈ Icc 0 a) : l x ^ 2 ≠ 0 :=
    pow_ne_zero _ (show 0 < l x by unfold l; linarith only [hd, hx.2]).ne'
  have hContinuousF : Continuous F := (continuous_hermiteFunction n).pow 2
  have hContinuousG : Continuous G := (continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_deriv_hermiteFunction n x).continuousAt).pow 2
  have hLF : Integrable LF := (integrable_indicator_iff measurableSet_Icc).mpr
    (hContinuousF.continuousOn.div hDen.continuousOn hNe).integrableOn_Icc
  have hLG : Integrable LG := (integrable_indicator_iff measurableSet_Icc).mpr
    (hContinuousG.continuousOn.div hDen.continuousOn hNe).integrableOn_Icc
  have hRF : Integrable RF := hF.indicator measurableSet_Ici
  have hRG : Integrable RG := hG.indicator measurableSet_Ici
  have hWInt : Integrable W planeVolume := (((hLF.mul_prod hRG).add (hLG.mul_prod hRF))).const_mul 4
  have hWNon (z : ℝ × ℝ) : 0 ≤ W z := by
    unfold W
    exact mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (indicator_nonneg (fun _ _ => by unfold F; positivity) _) (indicator_nonneg (fun _ _ => sq_nonneg _) _))
      (mul_nonneg (indicator_nonneg (fun _ _ => by unfold G; positivity) _) (indicator_nonneg (fun _ _ => sq_nonneg _) _)))
  have hJNon (z : ℝ × ℝ) : 0 ≤ J z := by unfold J hermiteUnweightedEdgeEnvelope; positivity
  have hENon (z : ℝ × ℝ) : 0 ≤ E z := oppositeSquareEnvelope_nonneg hB u m _
  let S : Set (ℝ × ℝ) := Iio a ×ˢ Ici a
  have hS : MeasurableSet S := measurableSet_Iio.prod measurableSet_Ici
  have hPoint (z : ℝ × ℝ) : S.indicator (fun z => hermiteProjectionKernel n z.1 z.2 ^ 2) z ≤
      E z + J z + W z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have hx : z.1 ≤ a := hz.1.le
      have hy : a ≤ z.2 := hz.2
      by_cases hLocal : a - d ≤ z.1 ∧ z.2 ≤ a + d
      · have hBandX : z.1 ∈ Icc (a - d) (a + d) := ⟨hLocal.1, by linarith only [hx, hd]⟩
        have hBandY : z.2 ∈ Icc (a - d) (a + d) := ⟨by linarith only [hy, hd], hLocal.2⟩
        obtain ⟨hK, hNum⟩ := hNear n hn' a ha hg z.1 hBandX z.2 hBandY
        have hShiftX : (shift z).1 = z.1 - a := by change z.1 + -a = _; ring
        have hShiftY : (shift z).2 = z.2 - a := by change z.2 + -a = _; ring
        have hShiftDist : (shift z).2 - (shift z).1 = z.2 - z.1 := by rw [hShiftX, hShiftY]; ring
        have hDist : (shift z).2 - (shift z).1 ≤ (2 : ℝ) ^ m * u := by
          rw [hShiftDist]
          exact (show z.2 - z.1 ≤ 2 * d by linarith only [hLocal.1, hLocal.2]).trans hWidth
        have hBound : hermiteProjectionKernel n z.1 z.2 ^ 2 ≤ E z := by
          apply le_oppositeSquareEnvelope_of_dist hB hu
            (by rw [hShiftX]; linarith only [hx]) (by rw [hShiftY]; linarith only [hy]) hDist
          · intro _
            refine hK.trans_eq ?_
            rw [show u = R⁻¹ from rfl, inv_pow, div_inv_eq_mul, hRsq]
          · intro hAway
            rw [hShiftDist] at hAway ⊢
            apply (le_div_iff₀ (pow_pos (hu.trans hAway) 2)).mpr
            rwa [mul_pow, show (z.1 - z.2) ^ 2 = (z.2 - z.1) ^ 2 by ring, mul_comm] at hNum
        linarith only [hBound, hJNon z, hWNon z]
      · by_cases hx₀ : z.1 < 0
        · have hDist : Real.sqrt (n : ℝ) / 4 ≤ |z.1 - z.2| := by
            rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
            have hL' : Real.sqrt (n : ℝ) ≤ L := Real.sqrt_le_sqrt (by
              unfold T
              linarith only [Nat.cast_nonneg (α := ℝ) n])
            linarith only [hL', ha, hx₀, hy]
          have hK := hermiteProjectionKernel_sq_le_far_quarter hn' hDist
          have hF₀ : 0 ≤ hermiteFunction n z.1 ^ 2 * hermiteFunction n z.2 ^ 2 := by positivity
          unfold J hermiteUnweightedEdgeEnvelope
          linarith only [hK, hENon z, hWNon z, hF₀]
        · have hx₀' : 0 ≤ z.1 := le_of_not_gt hx₀
          have hsep : d ≤ z.2 - z.1 := by
            rcases not_and_or.mp hLocal with h₁ | h₂
            · linarith only [lt_of_not_ge h₁, hy]
            · linarith only [lt_of_not_ge h₂, hx]
          have hDen₀ : 0 < l z.1 := by unfold l; linarith only [hd, hx]
          have hNearDist : l z.1 / 2 ≤ |z.1 - z.2| := by
            rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
            unfold l
            linarith only [hsep, hy]
          have hK := hermiteProjectionKernel_sq_le_upperMode (n := n) (by positivity : 0 < l z.1 / 2) hNearDist
          have hWx : W z = (F z.1 * G z.2 + G z.1 * F z.2) / (l z.1 / 2) ^ 2 := by
            unfold W LF LG RF RG
            rw [indicator_of_mem (show z.1 ∈ Icc 0 a from ⟨hx₀', hx⟩),
              indicator_of_mem (show z.1 ∈ Icc 0 a from ⟨hx₀', hx⟩),
              indicator_of_mem (show z.2 ∈ Ici a from hy), indicator_of_mem (show z.2 ∈ Ici a from hy)]
            field_simp [hDen₀.ne']
            ring
          rw [hWx]
          change hermiteProjectionKernel n z.1 z.2 ^ 2 ≤ _
          have hUn : F z.1 * F z.2 ≤ J z := by
            unfold F J hermiteUnweightedEdgeEnvelope
            exact le_add_of_nonneg_left (by positivity)
          exact hK.trans (add_le_add (hUn.trans (le_add_of_nonneg_left (hENon z))) le_rfl)
    · rw [indicator_of_notMem hz]
      exact add_nonneg (add_nonneg (hENon z) (hJNon z)) (hWNon z)
  have hEVal : (∫ z, E z ∂planeVolume) = B * (1 + 4 * (m : ℝ)) := by
    change (∫ z, oppositeSquareEnvelope B u m (shift z) ∂planeVolume) = _
    rw [hShift.integral_comp', integral_oppositeSquareEnvelope B hu m]
  have hWVal : (∫ z, W z ∂planeVolume) ≤ 8 * C * D := by
    obtain ⟨hL₁, hL₂⟩ := hLeft n a ha₀ hgQ
    obtain ⟨hR₁, hR₂⟩ := hRight n hn a ha hgQ
    have hF₁ : (∫ x, LF x) ≤ C * L / (g * R) := by unfold LF F l; rwa [integral_indicator measurableSet_Icc]
    have hD₁ : (∫ x, LG x) ≤ C * L / R := by unfold LG G l; rwa [integral_indicator measurableSet_Icc]
    have hF₂ : (∫ x, RF x) ≤ D * R / L := by unfold RF F; rwa [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have hD₂ : (∫ x, RG x) ≤ D * (g * R) / L := by unfold RG G; rwa [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have hF₂₀ : 0 ≤ ∫ x, RF x := integral_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _))
    have hD₂₀ : 0 ≤ ∫ x, RG x := integral_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _))
    have h₁ : (∫ x, LF x) * (∫ x, RG x) ≤ C * D := by
      refine (mul_le_mul hF₁ hD₂ hD₂₀ (by positivity)).trans_eq ?_
      field_simp [hL.ne', hR.ne', hg'.ne']
    have h₂ : (∫ x, LG x) * (∫ x, RF x) ≤ C * D := by
      refine (mul_le_mul hD₁ hF₂ hF₂₀ (by positivity)).trans_eq ?_
      field_simp [hL.ne', hR.ne']
    unfold W
    rw [integral_const_mul, integral_add (hLF.mul_prod hRG) (hLG.mul_prod hRF), integral_prod_mul LF RG,
      integral_prod_mul LG RF]
    linarith only [h₁, h₂]
  change (hermiteRestrictionGram n (Iio a) * (1 - hermiteRestrictionGram n (Iio a))).trace ≤ _
  rw [trace_hermiteRestrictionGram_variance_eq_cross n measurableSet_Iio, compl_Iio, Measure.prod_restrict]
  change (∫ z in S, hermiteProjectionKernel n z.1 z.2 ^ 2 ∂planeVolume) ≤ _
  rw [← integral_indicator hS]
  have hKin := (integrable_hermiteProjectionKernel_sq n).indicator hS
  have h := integral_mono hKin ((hEInt.add hJInt).add hWInt) hPoint
  change _ ≤ ∫ z, E z + J z + W z ∂planeVolume at h
  have hEJ : Integrable (fun z => E z + J z) planeVolume := hEInt.add hJInt
  rw [integral_add hEJ hWInt, integral_add hEInt hJInt, hEVal, show (∫ z, J z ∂planeVolume) = 33
    from integral_hermiteUnweightedEdgeEnvelope n] at h
  refine h.trans ?_
  have hLog : 0 ≤ (Nat.log 2 (2 * n + 1) : ℝ) := Nat.cast_nonneg _
  have hBound : 0 ≤ 8 * C * D + 33 := by positivity
  unfold m
  push_cast
  nlinarith only [hWVal, hLog, hB, mul_nonneg hB hLog, mul_nonneg hBound hLog]

end LevyProbe
