module

public import BJ2026.RieszSpectrum
public import Mathlib.Probability.Distributions.Beta

/-!
# The beta integral for two heat times
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}
open scoped Real
variable {a b p q t s : ℝ}
variable {c u r₀ β : ℝ} {F : ℝ → ℝ≥0∞} {C : ℝ≥0∞}

theorem during_scale (ht : 0 < t) (hf : Measurable F) :
    (∫⁻ s, F s ∂during t) = ENNReal.ofReal t * ∫⁻ u, F (t*u) ∂during 1 := by
  rw [during,during,← lintegral_indicator measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo,
    lintegral_dilate volume (hf.indicator measurableSet_Ioo) ht,Module.finrank_self,
    Nat.cast_one,ENNReal.rpow_one]
  refine congrArg (_ * ·) (lintegral_congr fun u => ?_)
  have h : t*u ∈ Ioo 0 t ↔ u ∈ Ioo 0 1 := by
    simp only [mem_Ioo,mul_pos_iff_of_pos_left ht,mul_lt_iff_lt_one_right ht]
  simp [indicator,smul_eq_mul,h]

theorem gammaWeight_eq (ha : 0 < a) (ht : 0 < t) (c : ℝ) :
    gammaWeight a c t =
      ENNReal.ofReal ((Real.Gamma a)⁻¹ * (Real.exp (-c*t) * t^(a-1))) := by
  rw [gammaWeight,expo,timePower,ENNReal.ofReal_rpow_of_pos ht,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_inv_of_pos (by positivity)]

theorem beta_time (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hu : u ∈ Ioo 0 1) (c : ℝ) :
    ENNReal.ofReal t * (gammaWeight a c (t*u) * gammaWeight b c (t-t*u)) =
      gammaWeight (a+b) c t * betaPDF a b u := by
  have hu₁ := hu.1
  have hu₂ := sub_pos.mpr hu.2
  have hu₃ : t-t*u = t*(1-u) := by ring
  have hp := beta_pos ha hb
  rw [hu₃,gammaWeight_eq ha (by positivity),gammaWeight_eq hb (by positivity),
    gammaWeight_eq (by positivity) ht,betaPDF_of_pos_lt_one hu.1 hu.2,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul ht.le,
    ← ENNReal.ofReal_mul (by positivity),Real.mul_rpow ht.le hu₁.le,
    Real.mul_rpow ht.le hu₂.le]
  have he : Real.exp (-c*t) =
      Real.exp (-c*(t*u)) * Real.exp (-c*(t*(1-u))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hq : t^(a+b-1) = t * (t^(a-1) * t^(b-1)) := by
    rw [← Real.rpow_add ht,show a+b-1 = 1+(a-1+(b-1)) by ring,Real.rpow_add ht,Real.rpow_one]
  rw [he,hq,beta]
  have hg := Real.Gamma_pos_of_pos (add_pos ha hb)
  have h₁ := Real.Gamma_pos_of_pos ha
  have h₂ := Real.Gamma_pos_of_pos hb
  congr 1
  field_simp

theorem time_weight_conv (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (c : ℝ) :
    (∫⁻ s, gammaWeight a c s * gammaWeight b c (t-s) ∂during t) =
      gammaWeight (a+b) c t := by
  have hm : Measurable (fun s => gammaWeight a c s * gammaWeight b c (t-s)) :=
    (gammaWeight_meas _ _).mul ((gammaWeight_meas _ _).comp
      (measurable_const.sub measurable_id))
  have h : (∫⁻ u, betaPDF a b u ∂during 1) = 1 := by
    rw [← lintegral_betaPDF_eq_one ha hb,lintegral_betaPDF]
    exact lintegral_congr_ae ((during_mem _).mono fun u hu => betaPDF_of_pos_lt_one hu.1 hu.2)
  rw [during_scale ht hm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ u, gammaWeight (a+b) c t * betaPDF a b u ∂during 1 :=
      lintegral_congr_ae ((during_mem _).mono fun u hu => beta_time ha hb ht hu c)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (gammaWeight_finite (add_pos ha hb) c ht),h,mul_one]

theorem gamma_triangle (ha : 0 < a) (hb : 0 < b) (c : ℝ) (hm : Measurable F) :
    (∫⁻ s, ∫⁻ t, gammaWeight a c s * gammaWeight b c t * F (s+t) ∂dt ∂dt) =
      ∫⁻ t, gammaWeight (a+b) c t * F t ∂dt := by
  have h : Measurable (Function.uncurry fun s t =>
      gammaWeight a c s * gammaWeight b c t * F (s+t)) :=
    (((gammaWeight_meas _ _).comp measurable_fst).mul
      ((gammaWeight_meas _ _).comp measurable_snd)).mul (hm.comp (measurable_fst.add measurable_snd))
  have e := time_triangle h 0
  simp only [laplace_zero,add_sub_cancel] at e
  rw [← e]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hm' : Measurable (fun s => gammaWeight a c s * gammaWeight b c (t-s)) :=
    (gammaWeight_meas _ _).mul ((gammaWeight_meas _ _).comp
      (measurable_const.sub measurable_id))
  rw [lintegral_mul_const _ hm',time_weight_conv ha hb ht]

end BJ2026
