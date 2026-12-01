module

public import Gaussian.DeformedShiftAnalyticKernel
public import Gaussian.DeformedShiftKernelWardBounds
public import Gaussian.DeformedShiftDenominatorStability
import Gaussian.DeformedShiftNativeDerivativeBounds
import Mathlib.Analysis.Complex.Liouville

/-! The exact free divided difference has the same two-sided Ward
bound as a finite sample transform. -/

@[expose] public section

noncomputable section

namespace LevyProbe

private theorem sqrt_mul_add_complement_le_one {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx₁ : x ≤ 1) (hy₁ : y ≤ 1) :
    Real.sqrt (x*y)+Real.sqrt ((1-x)*(1-y)) ≤ 1 := by
  have hxy : Real.sqrt (x*y) ≤ 1 := by
    have h : x*y ≤ 1 := by simpa only [one_mul] using mul_le_mul hx₁ hy₁ hy zero_le_one
    exact (Real.sqrt_le_sqrt h).trans_eq Real.sqrt_one
  have hz : 0 ≤ (1-x)*(1-y) := mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hy₁)
  have hGeom : Real.sqrt ((1-x)*(1-y)) ≤ 1-Real.sqrt (x*y) := by
    refine Real.sqrt_le_iff.2 ⟨sub_nonneg.mpr hxy,?_⟩
    have hL : 0 ≤ (Real.sqrt x-Real.sqrt y)^2 := sq_nonneg _
    rw [Real.sqrt_mul hx]
    nlinarith only [hL,Real.sq_sqrt hx,Real.sq_sqrt hy]
  linarith only [hGeom]

/-- The physical subordination Ward mass at one point, divided by its
strict stability gap, is the imaginary free transform over height. -/
theorem deformedShift_subordinate_wardRatio_eq_freeIm_div_height
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z.im ≠ 0) :
    let X := (n : ℝ)⁻¹*(∑ j, ‖deformedShiftSubordinatePole u t z j‖^2)
    X/(1-t*X) = |(deformedFreeStieltjesComplex u t z).im|/|z.im| := by
  intro X
  let w := deformedShiftSubordinatePoint u t z
  let M := |(deformedFreeStieltjesComplex u t z).im|
  let a := |z.im|
  have ha : 0 < a := abs_pos.mpr hz
  have hX : t*X < 1 := by
    simpa only [X,div_eq_mul_inv,mul_assoc] using deformedShiftSubordinatePole_ward_lt_one hn u ht hz
  have hChar : characteristic (eigenvalue u) t w = z := by
    unfold characteristic
    rw [← deformedFreeStieltjesComplex_eq_stieltjesVector hn u ht.le hz]
    unfold w deformedShiftSubordinatePoint
    ring
  have hEq : z.im = w.im*(1-t*X) := by
    have h := (congrArg Complex.im hChar).symm
    simpa only [characteristic_im,characteristicMass,Complex.normSq_eq_norm_sq,Fintype.card_fin,
      deformedShiftSubordinatePole,w,X,div_eq_mul_inv,mul_assoc] using h
  have hW : |w.im| = a+t*M := by
    have h := abs_im_deformedShift_referenceDenominator hn u ⟨0,hn⟩ ht.le hz
    simpa only [w,a,M,deformedShiftSubordinatePoint,Complex.add_im,Complex.sub_im,
      Complex.ofReal_im,sub_zero] using h
  have hEqAbs : a = (a+t*M)*(1-t*X) := by
    have h := congrArg abs hEq
    rw [abs_mul,hW,abs_of_nonneg (sub_nonneg.mpr hX.le)] at h
    exact h
  have hXM : (a+t*M)*X = M := by
    apply mul_left_cancel₀ ht.ne'
    linear_combination hEqAbs
  apply (div_eq_div_iff (sub_pos.mpr hX).ne' ha.ne').2
  calc
    X*a = X*((a+t*M)*(1-t*X)) := congrArg (fun x => X*x) hEqAbs
    _ = ((a+t*M)*X)*(1-t*X) := by ring
    _ = _ := by rw [hXM]

/-- Both spectral signs, including the diagonal, obey the sharp
Ward product for the physical free divided difference. -/
theorem norm_deformedShiftFreeDividedDifference_le_ward
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z q : ℂ} (hz : z.im ≠ 0) (hq : q.im ≠ 0) :
    ‖deformedShiftFreeDividedDifference u t z q‖ ≤
      Real.sqrt ((|(deformedFreeStieltjesComplex u t z).im|/|z.im|)*
        (|(deformedFreeStieltjesComplex u t q).im|/|q.im|)) := by
  let g := deformedShiftSubordinatePole u t
  let X (v : ℂ) := (n : ℝ)⁻¹*(∑ j, ‖g v j‖^2)
  let B := deformedShiftSubordinateProductTrace u t z q
  let d (v : ℂ) := 1-t*X v
  have hX (v : ℂ) : 0 ≤ X v := by unfold X; positivity
  have hTX (v : ℂ) (hv : v.im ≠ 0) : t*X v < 1 := by
    simpa only [X,g,div_eq_mul_inv,mul_assoc] using deformedShiftSubordinatePole_ward_lt_one hn u ht hv
  have hd (v : ℂ) (hv : v.im ≠ 0) : 0 < d v := sub_pos.mpr (hTX v hv)
  have hB : ‖B‖ ≤ Real.sqrt (X z*X q) := by
    unfold B deformedShiftSubordinateProductTrace
    rw [norm_mul,norm_inv,Complex.norm_natCast,Real.sqrt_mul (hX z)]
    have hC := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun i => ‖g z i‖) (fun i => ‖g q i‖)
    calc
      _ ≤ (n : ℝ)⁻¹*(∑ j, ‖g z j‖*‖g q j‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [g,norm_mul] using norm_sum_le Finset.univ (fun j => g z j*g q j)
      _ ≤ (n : ℝ)⁻¹*(Real.sqrt (∑ j, ‖g z j‖^2)*Real.sqrt (∑ j, ‖g q j‖^2)) :=
        mul_le_mul_of_nonneg_left hC (by positivity)
      _ = _ := by
        unfold X
        rw [Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ)⁻¹),Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ)⁻¹)]
        rw [show Real.sqrt ((n : ℝ)⁻¹)*(Real.sqrt (∑ j, ‖g z j‖^2))*
          (Real.sqrt ((n : ℝ)⁻¹)*Real.sqrt (∑ j, ‖g q j‖^2)) =
          (Real.sqrt ((n : ℝ)⁻¹))^2*(Real.sqrt (∑ j, ‖g z j‖^2)*Real.sqrt (∑ j, ‖g q j‖^2)) by ring]
        rw [Real.sq_sqrt (by positivity)]
  have hB' : t*‖B‖ ≤ Real.sqrt ((t*X z)*(t*X q)) := by
    refine (mul_le_mul_of_nonneg_left hB ht.le).trans_eq ?_
    rw [show (t*X z)*(t*X q) = t^2*(X z*X q) by ring,
      Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.le]
  have hComp := sqrt_mul_add_complement_le_one (mul_nonneg ht.le (hX z))
    (mul_nonneg ht.le (hX q)) (hTX z hz).le (hTX q hq).le
  have hDen : Real.sqrt (d z*d q) ≤ ‖1-(t : ℂ)*B‖ := by
    have hT := norm_add_le (1-(t : ℂ)*B) ((t : ℂ)*B)
    rw [sub_add_cancel,norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le] at hT
    unfold d
    linarith only [hB',hComp,hT]
  have hF := (deformedShiftFreeDividedDifference_eq_productTrace_div hn u ht hz hq).2
  change _ = B/(1-(t : ℂ)*B) at hF
  rw [hF,norm_div]
  refine (div_le_div₀ (Real.sqrt_nonneg _) hB (Real.sqrt_pos.2 (mul_pos (hd z hz) (hd q hq))) hDen).trans_eq ?_
  rw [← Real.sqrt_div (mul_nonneg (hX z) (hX q)),
    show (X z*X q)/(d z*d q) = (X z/d z)*(X q/d q) by ring]
  rw [deformedShift_subordinate_wardRatio_eq_freeIm_div_height hn u ht hz,
    deformedShift_subordinate_wardRatio_eq_freeIm_div_height hn u ht hq]

/-- An upper bound on the imaginary free transform on both spectra
specializes the sharp Ward bound to its two-height power profile. -/
theorem norm_deformedShiftFreeDividedDifference_le_sqrt_heights
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z q : ℂ} (hz : z.im ≠ 0) (hq : q.im ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (hZ : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    (hQ : |(deformedFreeStieltjesComplex u t q).im| ≤ M) :
    ‖deformedShiftFreeDividedDifference u t z q‖ ≤ M/Real.sqrt (|z.im| *|q.im|) := by
  refine (norm_deformedShiftFreeDividedDifference_le_ward hn u ht hz hq).trans ?_
  refine (Real.sqrt_le_sqrt (mul_le_mul (div_le_div_of_nonneg_right hZ (abs_nonneg _))
    (div_le_div_of_nonneg_right hQ (abs_nonneg _)) (by positivity) (by positivity))).trans_eq ?_
  rw [← mul_div_mul_comm,← pow_two,Real.sqrt_div (sq_nonneg M),Real.sqrt_sq hM]

/-- The physical derivative of the divided difference uses the same
mixed Ward profile and one clipped Cauchy radius. -/
theorem norm_deriv_deformedShiftFreeDividedDifference_le_ward_radius
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z q : ℂ} (hz : z.im ≠ 0) (hq : q.im ≠ 0)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (hRq : R ≤ |q.im|/2)
    (hZ : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    (hQ : ∀ v ∈ Metric.sphere q R, |(deformedFreeStieltjesComplex u t v).im| ≤ M) :
    ‖deriv (deformedShiftFreeDividedDifference u t z) q‖ ≤
      2*M/(R*Real.sqrt (|z.im| *|q.im|)) := by
  let a := |z.im|
  let b := |q.im|
  have ha : 0 < a := abs_pos.mpr hz
  have hb : 0 < b := abs_pos.mpr hq
  have hHalf (v : ℂ) (hv : v ∈ Metric.closedBall q R) : b/2 ≤ |v.im| :=
    half_abs_im_le_of_mem_closedBall (Metric.closedBall_subset_closedBall hRq hv)
  have hNe (v : ℂ) (hv : v ∈ Metric.closedBall q R) : v.im ≠ 0 := abs_pos.mp
    ((half_pos hb).trans_le (hHalf v hv))
  have hD : DifferentiableOn ℂ (deformedShiftFreeDividedDifference u t z) (Metric.closedBall q R) := by
    have h := differentiableOn_deformedShiftFreeDividedDifference hn u ht
    dsimp only at h
    have hF : DifferentiableOn ℂ (fun v : ℂ => (z,v)) (Metric.closedBall q R) :=
      DifferentiableOn.prodMk (differentiableOn_const (c := z)) differentiableOn_id
    exact h.comp hF (fun v hv => ⟨hz,hNe v hv⟩)
  have hDC : DiffContOnCl ℂ (deformedShiftFreeDividedDifference u t z) (Metric.ball q R) := by
    refine ⟨hD.mono Metric.ball_subset_closedBall,?_⟩
    rw [closure_ball q hR.ne']
    exact hD.continuousOn
  have hEdge (v : ℂ) (hv : v ∈ Metric.sphere q R) : ‖deformedShiftFreeDividedDifference u t z v‖ ≤
      2*M/Real.sqrt (a*b) := by
    have hvC := Metric.sphere_subset_closedBall hv
    refine (norm_deformedShiftFreeDividedDifference_le_sqrt_heights hn u ht hz (hNe v hvC) hM hZ (hQ v hv)).trans ?_
    change M/Real.sqrt (a*|v.im|) ≤ _
    have hRoot : Real.sqrt (a*b)/2 ≤ Real.sqrt (a*|v.im|) := by
      refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1 ?_
      rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      calc
        _ ≤ a*(b/2) := by nlinarith only [mul_nonneg ha.le hb.le]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hHalf v hvC) ha.le
    exact (div_le_div_of_nonneg_left hM (by positivity) hRoot).trans_eq (by ring)
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hDC hEdge).trans_eq (by ring)

end LevyProbe
