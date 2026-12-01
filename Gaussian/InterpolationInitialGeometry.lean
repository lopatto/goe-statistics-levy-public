module

public import Gaussian.InterpolationTraceMeshTransfer
public import Gaussian.InterpolationReferenceMass

/-! The matched initial ordered arrays have the exact central and exterior margins. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- Convex mixtures preserve the common rank approximation, the endpoints,
and the order used in the Gaussian interpolation. -/
theorem affineInterpolation_initialGeometry
    {n : ℕ} {lo hi : Fin n} (h : lo ≤ hi) {a b g G : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) {f₀ f₁ : ℝ → ℝ} {x₀ x₁ : Fin n → ℝ}
    (hx₀ : Monotone x₀) (hx₁ : Monotone x₁)
    (hMatch₀ : ∀ i ∈ Icc lo hi, |x₀ i-f₀ i| ≤ b)
    (hMatch₁ : ∀ i ∈ Icc lo hi, |x₁ i-f₁ i| ≤ b)
    (hRange₀ : ∀ u ∈ Icc (lo : ℝ) (hi : ℝ), |f₀ u| ≤ G)
    (hRange₁ : ∀ u ∈ Icc (lo : ℝ) (hi : ℝ), |f₁ u| ≤ G)
    (hLeft₀ : f₀ lo ≤ -g) (hLeft₁ : f₁ lo ≤ -g)
    (hRight₀ : g ≤ f₀ hi) (hRight₁ : g ≤ f₁ hi) :
    let x := affineSpectralPosition x₀ (fun i => x₁ i-x₀ i) a
    let f := affineSpectralPosition f₀ (fun u => f₁ u-f₀ u) a
    Monotone x ∧ (∀ i ∈ Icc lo hi, |x i-f i| ≤ b) ∧
      (∀ u ∈ Icc (lo : ℝ) (hi : ℝ), |f u| ≤ G) ∧ f lo ≤ -g ∧ g ≤ f hi ∧
      (∀ i < lo, x i ≤ f lo+b) ∧ (∀ i > hi, f hi-b ≤ x i) := by
  intro x f
  have ha : 0 ≤ 1-a := sub_nonneg.mpr ha₁
  have hx (i : Fin n) : x i = (1-a)*x₀ i+a*x₁ i := by simp only [x,affineSpectralPosition]; ring
  have hf (u : ℝ) : f u = (1-a)*f₀ u+a*f₁ u := by simp only [f,affineSpectralPosition]; ring
  have hSum (u v R : ℝ) (hu : |u| ≤ R) (hv : |v| ≤ R) : |(1-a)*u+a*v| ≤ R := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg ha₀]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv ha₀)).trans_eq (by ring)
  have hM : Monotone x := by
    intro i j hij
    rw [hx,hx]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx₀ hij) ha) (mul_le_mul_of_nonneg_left (hx₁ hij) ha₀)
  have hMatch (i : Fin n) (hi' : i ∈ Icc lo hi) : |x i-f i| ≤ b := by
    rw [hx,hf,show (1-a)*x₀ i+a*x₁ i-((1-a)*f₀ i+a*f₁ i) =
      (1-a)*(x₀ i-f₀ i)+a*(x₁ i-f₁ i) by ring]
    exact hSum _ _ _ (hMatch₀ i hi') (hMatch₁ i hi')
  refine ⟨hM,hMatch,fun u hu => by rw [hf]; exact hSum _ _ _ (hRange₀ u hu) (hRange₁ u hu),?_,?_,?_,?_⟩
  · rw [hf]
    exact (add_le_add (mul_le_mul_of_nonneg_left hLeft₀ ha)
      (mul_le_mul_of_nonneg_left hLeft₁ ha₀)).trans_eq (by ring)
  · rw [hf]
    exact (show g = (1-a)*g+a*g by ring).le.trans
      (add_le_add (mul_le_mul_of_nonneg_left hRight₀ ha) (mul_le_mul_of_nonneg_left hRight₁ ha₀))
  · intro i hi'
    have hL := (abs_le.mp (hMatch lo ⟨le_rfl,h⟩)).2
    linarith only [hM hi'.le,hL]
  · intro i hi'
    have hH := (abs_le.mp (hMatch hi ⟨h,le_rfl⟩)).1
    linarith only [hM hi'.le,hH]

/-- Outside the matched interval both starting spectra have the same sign.
Inside it the first spectrum lies in the broad center height. -/
theorem interpolationInitial_sign_or_small
    {n : ℕ} {lo hi : Fin n} (h : lo ≤ hi) {b g G R : ℝ}
    (hb : b ≤ g) (hR : R+b ≤ G) {f₀ f₁ : ℝ → ℝ} {x₀ x₁ : Fin n → ℝ}
    (hx₀ : Monotone x₀) (hx₁ : Monotone x₁)
    (hMatch₀ : ∀ i ∈ Icc lo hi, |x₀ i-f₀ i| ≤ b)
    (hMatch₁ : ∀ i ∈ Icc lo hi, |x₁ i-f₁ i| ≤ b)
    (hRange₀ : ∀ u ∈ Icc (lo : ℝ) (hi : ℝ), |f₀ u| ≤ R)
    (hLeft₀ : f₀ lo ≤ -g) (hLeft₁ : f₁ lo ≤ -g)
    (hRight₀ : g ≤ f₀ hi) (hRight₁ : g ≤ f₁ hi) :
    ∀ i, |x₀ i| ≤ G ∨ (0 ≤ x₀ i ∧ 0 ≤ x₁ i) ∨ (x₀ i ≤ 0 ∧ x₁ i ≤ 0) := by
  intro i
  by_cases hL : i < lo
  · have hL₀ := (abs_le.mp (hMatch₀ lo ⟨le_rfl,h⟩)).2
    have hL₁ := (abs_le.mp (hMatch₁ lo ⟨le_rfl,h⟩)).2
    exact Or.inr (Or.inr ⟨by linarith only [hx₀ hL.le,hL₀,hLeft₀,hb],
      by linarith only [hx₁ hL.le,hL₁,hLeft₁,hb]⟩)
  by_cases hU : hi < i
  · have hU₀ := (abs_le.mp (hMatch₀ hi ⟨h,le_rfl⟩)).1
    have hU₁ := (abs_le.mp (hMatch₁ hi ⟨h,le_rfl⟩)).1
    exact Or.inr (Or.inl ⟨by linarith only [hx₀ hU.le,hU₀,hRight₀,hb],
      by linarith only [hx₁ hU.le,hU₁,hRight₁,hb]⟩)
  apply Or.inl
  have hI : i ∈ Icc lo hi := ⟨le_of_not_gt hL,le_of_not_gt hU⟩
  have hi' : (i : ℝ) ∈ Icc (lo : ℝ) (hi : ℝ) := ⟨by exact_mod_cast hI.1,by exact_mod_cast hI.2⟩
  have hTri := abs_sub_le (x₀ i) (f₀ i) 0
  simp only [sub_zero] at hTri
  exact hTri.trans ((add_le_add (hMatch₀ i hI) (hRange₀ i hi')).trans (by linarith only [hR]))

/-- An interior energy margin keeps every shifted Cauchy core away from all
endpoint and exterior atoms. -/
theorem interpolationReference_shiftedCore_inside
    {n : ℕ} {lo hi : Fin n} {f : ℝ → ℝ} {x : Fin n → ℝ}
    {q g b h r E W : ℝ} (hq : q ≤ 1) (hf₀ : f lo ≤ -g) (hf₁ : g ≤ f hi)
    (hE : E ∈ Icc (q*f lo) (q*f hi)) (hShift : |W-E| ≤ h)
    (hMargin : b+h+r < (1-q)*g) (hb : 0 ≤ b)
    (hLower : ∀ i < lo, x i ≤ f lo+b) (hUpper : ∀ i > hi, f hi-b ≤ x i) :
    let J := Icc (W-r) (W+r)
    J ⊆ Ioo (f lo) (f hi) ∧
      (∀ i : Fin n, i ∉ Icc lo hi → interpolationExtendedPath lo hi f x i ∉ J) := by
  intro J
  have hS := abs_le.mp hShift
  have hA := mul_le_mul_of_nonneg_left hf₀ (sub_nonneg.mpr hq)
  have hB := mul_le_mul_of_nonneg_left hf₁ (sub_nonneg.mpr hq)
  have hL : f lo+b < W-r := by nlinarith only [hA,hS.1,hE.1,hMargin]
  have hR : W+r < f hi-b := by nlinarith only [hB,hS.2,hE.2,hMargin]
  refine ⟨fun z hz => ⟨by linarith only [hz.1,hL,hb],by linarith only [hz.2,hR,hb]⟩,?_⟩
  intro i hi' hI
  rw [interpolationExtendedPath_rank_of_notMem f x hi'] at hI
  rcases not_and_or.mp (show ¬ (lo ≤ i ∧ i ≤ hi) from hi') with hLow | hHigh
  · exact (not_le_of_gt hL) (hI.1.trans (hLower i (lt_of_not_ge hLow)))
  · exact (not_le_of_gt hR) ((hUpper i (lt_of_not_ge hHigh)).trans hI.2)

end LevyProbe
