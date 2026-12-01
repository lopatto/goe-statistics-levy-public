module

public import Local.SmallBootstrapRates
public import Local.SmallSpectralVariation

/-! The actual angular and diagonal moments vary by vanishing amounts across the mesh. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

/-- `localsmallalpha`: a grid of spacing `N⁻⁵` suffices for every allowed choice
of the near-zero exponent. This controls neighboring and nearest-grid points. -/
theorem eventually_smallMeshVariation {α δ a b : ℝ} (hα : α ∈ Ioo 0 2) (hδ : 0 < δ)
    (hδ₁ : δ < 1/2) (ha : 0 < a) (hb : 0 < b) :
    let β := α/2
    let s := β*(1-δ)
    let hβ : 0 < β := half_pos hα.1
    let hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
    let hs : 0 < s := mul_pos hβ (by linarith)
    ∀ᶠ n : ℕ in atTop, ∀ (P : Measure (UpperEntries n)) [IsProbabilityMeasure P],
      ∀ (j : Fin n) (E E' η η' : ℝ) (hη : (n:ℝ)^(δ-1/2) ≤ η) (hη' : (n:ℝ)^(δ-1/2) ≤ η')
        (hp : 0 < η) (hp' : 0 < η'),
        ‖((E:ℂ)+Complex.I*(η:ℂ))-((E':ℂ)+Complex.I*(η':ℂ))‖ ≤ 2*(n:ℝ)^(-5:ℝ) →
        ‖smallAngularMean hβ hβ₁ hs P j E η hp-smallAngularMean hβ hβ₁ hs P j E' η' hp'‖ ≤ a ∧
        |smallDiagonalSecondMoment P j E η-smallDiagonalSecondMoment P j E' η'| ≤ b := by
  intro β s hβ hβ₁ hs
  have hsβ : s < β := mul_lt_of_lt_one_right hβ (by linarith)
  have hsHalf : β/2 < s := by
    have h := mul_lt_mul_of_pos_left (show (1:ℝ)/2 < 1-δ by linarith) hβ
    dsimp [s] at *
    linarith only [h]
  let K := Real.Gamma (1-β)*(4*2^β)
  let L := Real.Gamma (1-β)*(8*β*2^s)
  have hPower {e : ℝ} (he : 0 < e) : Tendsto (fun n : ℕ => (n:ℝ)^(-e)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop
  have h₁ := (hPower (show 0 < 4*β by positivity)).const_mul K
  have h₂ := (hPower (show 0 < 4*s-(β-s)/2 by linarith only [hsHalf,hβ])).const_mul L
  have h₃ := (hPower (show (0:ℝ) < 7/2 by norm_num)).const_mul (4:ℝ)
  have hv : Tendsto (fun n : ℕ => K*(n:ℝ)^(-(4*β))+L*(n:ℝ)^(-(4*s-(β-s)/2))) atTop (𝓝 0) :=
    by simpa only [mul_zero,add_zero] using h₁.add h₂
  have hv' : Tendsto (fun n : ℕ => 4*(n:ℝ)^(-(7/2):ℝ)) atTop (𝓝 0) :=
    by simpa only [mul_zero] using h₃
  filter_upwards [eventually_ge_atTop (1:ℕ), hv.eventually_lt_const ha, hv'.eventually_lt_const hb]
    with n hn hA hB
  intro P _ j E E' η η' hη hη' hp hp' hdist
  let N := (n:ℝ)
  let f := N^(-(1/2):ℝ)
  let e := 2*N^(-4:ℝ)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN := zero_lt_one.trans_le hN₁
  have hf : 0 < f := Real.rpow_pos_of_pos hN _
  have hFloor : f ≤ N^(δ-1/2) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hfη := hFloor.trans hη
  have hfη' := hFloor.trans hη'
  have hProd := mul_le_mul hfη hfη' hf.le hp.le
  have he : ‖((E:ℂ)+Complex.I*(η:ℂ))-((E':ℂ)+Complex.I*(η':ℂ))‖/(η*η') ≤ e := by
    calc
      _ ≤ (2*N^(-5:ℝ))/(η*η') := div_le_div_of_nonneg_right hdist (mul_pos hp hp').le
      _ ≤ (2*N^(-5:ℝ))/(f*f) := div_le_div_of_nonneg_left (by positivity) (mul_pos hf hf) hProd
      _ = e := by
        unfold e f
        rw [← Real.rpow_add hN, mul_div_assoc, ← Real.rpow_sub hN]
        congr 2
        norm_num
  have hInv : f⁻¹ = N^(1/2:ℝ) := by unfold f; rw [Real.rpow_neg hN.le, inv_inv]
  constructor
  · refine (norm_smallAngularMean_sub_le hβ hβ₁ hs hsβ P j E E' η η' hf hfη hfη' he).trans ?_
    apply le_trans _ hA.le
    change _ ≤ K*N^(-(4*β))+L*N^(-(4*s-(β-s)/2))
    rw [hInv]
    unfold e
    rw [Real.mul_rpow (z := β) (by norm_num : 0 ≤ (2:ℝ)) (Real.rpow_nonneg hN.le _),
      Real.mul_rpow (z := s) (by norm_num : 0 ≤ (2:ℝ)) (Real.rpow_nonneg hN.le _),
      ← Real.rpow_mul hN.le, ← Real.rpow_mul hN.le, ← Real.rpow_mul hN.le]
    have hExp₁ : (-4:ℝ)*β = -(4*β) := by ring
    have hExp₂ : (1/2:ℝ)*(β-s)+(-4)*s = -(4*s-(β-s)/2) := by ring
    rw [hExp₁]
    unfold K L
    apply le_of_eq
    calc
      _ = Real.Gamma (1-β)*(4*2^β)*N^(-(4*β)) +
          Real.Gamma (1-β)*(8*β*2^s)*(N^((1/2)*(β-s))*N^((-4)*s)) := by ring
      _ = _ := by rw [← Real.rpow_add hN,hExp₂]
  · refine (abs_smallDiagonalSecondMoment_sub_le P j E E' η η' hf hfη hfη' he).trans ?_
    apply le_trans _ hB.le
    change 2*f⁻¹*e ≤ 4*N^(-(7/2):ℝ)
    rw [hInv]
    unfold e
    apply le_of_eq
    calc
      _ = 4*(N^(1/2:ℝ)*N^(-4:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hN, show (1/2:ℝ)+(-4)=-(7/2) by norm_num]

end LevyProbe
