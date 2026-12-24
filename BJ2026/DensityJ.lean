module

public import BJ2026.SpatialJ
public import BJ2026.WaveBoundary

/-!
# Spatial estimates before testing the time exponent
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {D : ST d → ℝ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β α a b c : ℝ} {C : ℝ≥0∞} {τ : Measure (Space d)}

theorem columnJ_bessel (ha : 0 < a) (hp : 1 ≤ p) {f : Space d → ℝ≥0∞}
    (hf : Measurable f) (hg : G t = spatialLaw f) :
    columnJ (detProfile G (bessel d a)) p t ≤ (∫⁻ x, f x ^ p) ^ (p/2)⁻¹ := by
  have hp' := zero_lt_one.trans_le hp
  exact (columnJ_detProfile_le _ _ hp' t).trans
    (ENNReal.rpow_le_rpow (kPower_bessel ha hp hf hg) (by positivity))

theorem columnJ_riesz (r : RieszRange d a p q) {f : Space d → ℝ≥0∞}
    (hf : Measurable f) (hg : G t = spatialLaw f) (hfin : spatialNorm q f ≠ ∞) :
    columnJ (detProfile G (riesz d a)) p t ≤
      rieszBound d a p q ^ (2:ℝ) * (∫⁻ x, f x ^ q) ^ (q/2)⁻¹ := by
  have hp := r.target
  refine (columnJ_detProfile_le _ _ hp t).trans ((ENNReal.rpow_le_rpow
    (kPower_riesz r hf hg hfin) (by positivity : 0 ≤ (p/2)⁻¹)).trans ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul,show p*(p/2)⁻¹ = 2 by field_simp,spatialNorm,
    ← ENNReal.rpow_mul,show q⁻¹*2 = (q/2)⁻¹ by ring]

theorem DensityEstimate.bessel_J (h : DensityEstimate G p b) (ha : 0 < a)
    (hp : 1 ≤ p) : SpatialBound (detProfile G (BJ2026.bessel d a)) p (b*(p/2)⁻¹) := by
  obtain ⟨C,hC,h⟩ := h
  refine spatialBound_of_power (zero_lt_one.trans_le hp) hC (fun t ht => ?_)
  obtain ⟨f,hf,hg,he⟩ := h t ht
  exact (kPower_bessel ha hp hf hg).trans he

theorem DensityEstimate.riesz_J (h : DensityEstimate G q b) (r : RieszRange d a p q) :
    SpatialBound (detProfile G (BJ2026.riesz d a)) p (b*(q/2)⁻¹) := by
  obtain ⟨C,hC,h⟩ := h
  have hq := zero_lt_one.trans r.source
  have hq' : 0 ≤ (q/2)⁻¹ := by positivity
  refine ⟨_,ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two (rieszBound_finite r))
    (ENNReal.rpow_ne_top_of_nonneg hq' hC),fun t ht => ?_⟩
  obtain ⟨f,hf,hg,he⟩ := h t ht
  have hfin : spatialNorm q f ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_pos.mpr hq).le
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (timePower_finite _ ht)) he)
  refine (columnJ_riesz r hf hg hfin).trans ?_
  rw [mul_assoc,← timePower_pow,← ENNReal.mul_rpow_of_nonneg _ _ hq']
  exact mul_le_mul_right (ENNReal.rpow_le_rpow he hq') _

end BJ2026
