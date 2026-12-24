module

public import BJ2026.SpatialYoung
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Dilation and polar integration for the Riesz kernel
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {f g k : Space d → ℝ≥0∞} {p q z a t : ℝ} {A B C : ℝ≥0∞}

open Metric

theorem lintegral_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {F : E → ℝ≥0∞} (hm : Measurable F) (ht : 0 < t) :
    (∫⁻ x, F x ∂μ) = (ENNReal.ofReal t) ^ (Module.finrank ℝ E : ℝ) *
      ∫⁻ y, F (t • y) ∂μ := by
  rw [← lintegral_map hm (show Measurable (fun x : E => t • x) from
      measurable_const.smul measurable_id),
    Measure.map_addHaar_smul _ ht.ne',lintegral_smul_measure,smul_eq_mul,
    abs_of_pos (by positivity),ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.rpow_natCast,ENNReal.ofReal_pow ht.le,← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness),one_mul]

theorem spatial_dilate (hf : Measurable f) (ht : 0 < t) :
    (∫⁻ x, f x) = (ENNReal.ofReal t) ^ (d:ℝ) * ∫⁻ y, f (t • y) := by
  simpa only [Space,finrank_euclideanSpace,Fintype.card_fin] using
    lintegral_dilate volume hf ht

/-- Powers are given their real-valued convention at zero. The value
at zero is immaterial for these Lebesgue integrals. -/
def radialPow (d : ℕ) (a : ℝ) (x : Space d) := ENNReal.ofReal (‖x‖ ^ a)

theorem radialPow_meas (d : ℕ) (a : ℝ) : Measurable (radialPow d a) :=
  (measurable_id.norm.pow_const a).ennreal_ofReal

theorem radialPow_dilate (ht : 0 < t) (a : ℝ) (x : Space d) :
    radialPow d a (t • x) = ENNReal.ofReal t ^ a * radialPow d a x := by
  rw [radialPow,radialPow,norm_smul,Real.norm_of_nonneg ht.le,
    Real.mul_rpow ht.le (norm_nonneg _),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_pos ht]

theorem radialPow_power (hp : 0 < p) (a : ℝ) (x : Space d) :
    radialPow d a x ^ p = radialPow d (a*p) x := by
  rw [radialPow,radialPow,ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    Real.rpow_mul (norm_nonneg _)]

theorem radial_dim (hd : 0 < d) (a : ℝ) (ht : 0 < t) :
    t ^ (Module.finrank ℝ (Space d) - 1) • (t ^ a) = t ^ ((d:ℝ)-1+a) := by
  simp only [Space,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul]
  rw [← Real.rpow_natCast,Nat.cast_sub hd,Nat.cast_one,← Real.rpow_add ht]

theorem radial_integrable_iff (hd : 0 < d) (ht : 0 < t) :
    IntegrableOn (fun x : Space d => ‖x‖^a) (ball 0 t) volume ↔ -(d:ℝ) < a := by
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [integrableOn_fun_norm_addHaar volume (f := fun x : ℝ => x^a),
    integrableOn_congr_fun (s := Ioo 0 t) (g := fun x : ℝ => x^((d:ℝ)-1+a))
      (fun x hx => radial_dim hd a hx.1) measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff ht]
  constructor <;> intro h <;> linarith

theorem radial_tail_iff (hd : 0 < d) (ht : 0 < t) :
    IntegrableOn (fun x : Space d => ‖x‖^a) (ball 0 t)ᶜ volume ↔ a < -(d:ℝ) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let u := (Ici t).indicator (fun x : ℝ => x^a)
  have he : (ball (0 : Space d) t)ᶜ.indicator (fun x => ‖x‖^a) = fun x => u ‖x‖ := by
    ext x
    simp [u,indicator]
  rw [← integrable_indicator_iff measurableSet_ball.compl,he,
    integrable_fun_norm_addHaar volume (f := u)]
  have eq : EqOn (fun x : ℝ => x^(Module.finrank ℝ (Space d) - 1) • u x)
      ((Ici t).indicator (fun x : ℝ => x^((d:ℝ)-1+a))) (Ioi 0) := by
    intro x hx
    by_cases h : x ∈ Ici t
    · simp only [u,indicator_of_mem h,radial_dim hd a hx]
    · simp [u,indicator_of_notMem h]
  rw [integrableOn_congr_fun eq measurableSet_Ioi,integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet,
    inter_eq_left.mpr (Ici_subset_Ioi.mpr ht),integrableOn_Ici_iff_integrableOn_Ioi,
    integrableOn_Ioi_rpow_iff ht]
  constructor <;> intro h <;> linarith

theorem radial_lintegral {S : Set (Space d)} :
    (∫⁻ x in S, radialPow d a x) ≠ ∞ ↔
      IntegrableOn (fun x : Space d => ‖x‖^a) S volume := by
  have h : Measurable (fun x : Space d => ‖x‖ ^ a) := measurable_id.norm.pow_const _
  rw [IntegrableOn]
  simp only [Integrable,h.aestronglyMeasurable,true_and,HasFiniteIntegral,← ofReal_norm,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),radialPow,lt_top_iff_ne_top]

end BJ2026
