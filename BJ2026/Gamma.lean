module

public import BJ2026.Moments
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance

/-!
# Examples 1 and 2. Gamma and variance Gamma marks

The variance parameter v belongs to the Gamma clock. The parameters
c₊ and c₋ give two positive rates, with θ as the drift of the Brownian
motion before the random time change.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BJ2026

def gammaDensity (a b z : ℝ) := ENNReal.ofReal (a * Real.exp (-(b*z)) / z)

def gammaMarks (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (gammaDensity a b)

theorem gammaDensity_meas (a b : ℝ) : Measurable (gammaDensity a b) := by
  unfold gammaDensity
  fun_prop

theorem gammaMarks_zero (a b : ℝ) : gammaMarks a b {0} = 0 := by
  unfold gammaMarks
  exact measure_singleton _

/-- Example 1. The pth moment of the Lévy measure, for all real p > 0. -/
theorem gammaMarkMoment {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    markMoment (gammaMarks a b) p = ENNReal.ofReal (a * Real.Gamma p * b^(-p)) := by
  let F (z : ℝ) := a * (z^(p-1) * Real.exp (-(b*z)))
  have he : (∫ z in Ioi 0, F z) = a * Real.Gamma p * b^(-p) := by
    unfold F
    rw [integral_const_mul,Real.integral_rpow_mul_exp_neg_mul_Ioi hp hb,
      Real.div_rpow zero_le_one hb.le,Real.one_rpow, Real.rpow_neg hb.le]
    ring
  have hi : IntegrableOn F (Ioi 0) := by
    by_contra hn
    have e := integral_undef hn
    rw [he] at e
    exact (by positivity : 0 < a * Real.Gamma p * b ^ (-p)).ne' e
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have h := (mem_Ioi.mp hz).le
    change 0 ≤ a * (z^(p-1)*Real.exp (-(b*z)))
    positivity
  rw [markMoment,moment,gammaMarks,lintegral_withDensity_eq_lintegral_mul _
    (gammaDensity_meas a b) (measurable_id.eNorm.pow_const p),
    ← he,ofReal_integral_eq_lintegral_ofReal hi hnn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have h : 0 < z := hz
  simp only [F,Pi.mul_apply,gammaDensity,id_eq,Real.eNorm_eq_ofReal_abs,abs_of_pos h,
    ENNReal.ofReal_rpow_of_nonneg h.le hp.le]
  rw [← ENNReal.ofReal_mul (by positivity),Real.rpow_sub_one h.ne']
  congr 1
  ring

theorem gammaFirst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    markMoment (gammaMarks a b) 1 = ENNReal.ofReal (a/b) := by
  rw [gammaMarkMoment ha hb (by norm_num),Real.Gamma_one,Real.rpow_neg hb.le,Real.rpow_one,
    mul_one,div_eq_mul_inv]

theorem gammaSecond {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    markMoment (gammaMarks a b) 2 = ENNReal.ofReal (a/b^2) := by
  have h : Real.Gamma 2 = 1 := by
    simp
  rw [gammaMarkMoment ha hb (by norm_num),h,Real.rpow_neg hb.le,Real.rpow_two,mul_one,
    div_eq_mul_inv]

def cPlus (θ σ v : ℝ) := (Real.sqrt (θ^2 + 2*σ^2/v) + θ)/2
def cMinus (θ σ v : ℝ) := (Real.sqrt (θ^2 + 2*σ^2/v) - θ)/2

theorem rates_positive (θ : ℝ) {σ v : ℝ} (hs : 0 < σ) (hv : 0 < v) :
    0 < cPlus θ σ v ∧ 0 < cMinus θ σ v := by
  have h : |θ| < Real.sqrt (θ^2 + 2*σ^2/v) := by
    rw [Real.lt_sqrt (abs_nonneg _),sq_abs]
    exact lt_add_of_pos_right _ (by positivity)
  unfold cPlus cMinus
  constructor <;> linarith [le_abs_self θ, neg_le_abs θ]

theorem rates_difference (θ σ v : ℝ) : cPlus θ σ v - cMinus θ σ v = θ := by
  unfold cPlus cMinus
  ring

theorem rates_product (θ σ : ℝ) {v : ℝ} (hv : 0 < v) :
    2*v*cPlus θ σ v*cMinus θ σ v = σ^2 := by
  have h := Real.sq_sqrt (by positivity : 0 ≤ θ^2 + 2*σ^2/v)
  unfold cPlus cMinus
  calc
    _ = v/2 * (Real.sqrt (θ^2 + 2*σ^2/v)^2 - θ^2) := by ring
    _ = _ := by rw [h]; field_simp; ring

/-- The variance rate contains v θ² as well as the Brownian variance. -/
theorem varianceGammaRate (θ σ : ℝ) {v : ℝ} (hv : 0 < v) :
    v * (cPlus θ σ v ^ 2 + cMinus θ σ v ^ 2) = σ^2 + v*θ^2 := by
  have h := congrArg (fun z : ℝ => v*z^2) (rates_difference θ σ v)
  linarith [rates_product θ σ hv]

def bilateralMarks (a b c : ℝ) : Measure ℝ :=
  gammaMarks a b + (gammaMarks a c).map (fun z => -z)

theorem bilateralMoment (a b c p : ℝ) :
    markMoment (bilateralMarks a b c) p =
      markMoment (gammaMarks a b) p + markMoment (gammaMarks a c) p := by
  unfold markMoment moment bilateralMarks
  rw [lintegral_add_measure,lintegral_map (measurable_id.eNorm.pow_const p) measurable_neg]
  simp

def varianceGammaMarks (θ σ v : ℝ) :=
  bilateralMarks (1/v) (1/(v*cPlus θ σ v)) (1/(v*cMinus θ σ v))

theorem varianceGammaMoments (θ : ℝ) {σ v p : ℝ} (hs : 0 < σ) (hv : 0 < v)
    (hp : 0 < p) : markMoment (varianceGammaMarks θ σ v) p ≠ ∞ := by
  obtain ⟨hu,hd⟩ := rates_positive θ hs hv
  rw [varianceGammaMarks,bilateralMoment,gammaMarkMoment (by positivity) (by positivity) hp,
    gammaMarkMoment (by positivity) (by positivity) hp]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩

theorem varianceGammaSecond (θ : ℝ) {σ v : ℝ} (hs : 0 < σ) (hv : 0 < v) :
    markMoment (varianceGammaMarks θ σ v) 2 = ENNReal.ofReal (σ^2 + v*θ^2) := by
  obtain ⟨hu,hd⟩ := rates_positive θ hs hv
  rw [varianceGammaMarks,bilateralMoment,gammaSecond (by positivity) (by positivity),
    gammaSecond (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← varianceGammaRate θ σ hv]
  congr 1
  field_simp

/-- Characteristic-factor identity with the corrected drift. -/
theorem varianceGammaFactor (θ σ u : ℝ) {v : ℝ} (hv : 0 < v) :
    (1 - Complex.I*u*v*(cPlus θ σ v:ℂ)) * (1 + Complex.I*u*v*(cMinus θ σ v:ℂ)) =
      1 - Complex.I*u*θ*v + (u:ℂ)^2 * (σ:ℂ)^2 * v/2 := by
  have hp : 2*(v:ℂ)*cPlus θ σ v*cMinus θ σ v = (σ:ℂ)^2 := by
    exact_mod_cast rates_product θ σ hv
  have hd : (cPlus θ σ v:ℂ) - cMinus θ σ v = θ := by
    exact_mod_cast rates_difference θ σ v
  calc
    _ = 1 - Complex.I*u*((cPlus θ σ v:ℂ)-cMinus θ σ v)*v -
          Complex.I^2 * (u:ℂ)^2 * (2*(v:ℂ)*cPlus θ σ v*cMinus θ σ v) * v/2 := by ring
    _ = _ := by rw [hd,hp,Complex.I_sq]; ring

end BJ2026
