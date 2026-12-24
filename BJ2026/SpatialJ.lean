module

public import BJ2026.Sufficiency
public import BJ2026.PhysicalColumn
public import BJ2026.ConvolutionEstimate

/-!
# The squared spatial norm in Remark 6 and Theorem 4.1
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {D : ST d → ℝ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β α a b c : ℝ} {C : ℝ≥0∞} {τ : Measure (Space d)}

theorem columnJ_norm (hD : Measurable D) (hp : 0 < p) (t : ℝ) :
    columnJ D p t = eLpNorm (fun x => D (t,x)) (ENNReal.ofReal p) volume ^ (2:ℝ) := by
  have hm : Measurable (fun x => D (t,x)) := hD.comp measurable_prodMk_left
  rw [columnJ,columnPower,moment,eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le,← ENNReal.rpow_mul,show 1/p*2 = (p/2)⁻¹ by ring]

theorem columnJ_detProfile_le (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (hp : 0 < p) (t : ℝ) :
    columnJ (detProfile G κ) p t ≤ kPower G κ p t ^ (p/2)⁻¹ := by
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
  exact ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) hp.le

theorem columnJ_detProfile [IsSFiniteKernel G] (hk : Measurable κ) (hn : ∀ x, 0 ≤ κ x)
    (hp : 0 < p) (hf : kPower G κ p t ≠ ∞) :
    columnJ (detProfile G κ) p t = kPower G κ p t ^ (p/2)⁻¹ := by
  unfold columnJ columnPower moment kPower
  congr 1
  apply lintegral_congr_ae
  have hm : Measurable (fun x => profile G κ (t,x)) := (profile_meas G hk).comp measurable_prodMk_left
  filter_upwards [ae_lt_top (hm.pow_const p) hf] with x hx
  have hi : Integrable (fun y => κ (x-y)) (G t) := by
    refine ⟨(hk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_def]
    change profile G κ (t,x) < ∞
    exact lt_top_iff_ne_top.mpr fun he => hx.ne (by rw [he,ENNReal.top_rpow_of_pos hp])
  rw [detProfile,Real.eNorm_of_nonneg (integral_nonneg fun _ => hn _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => hn _)]
  simp only [profile,Real.eNorm_of_nonneg (hn _)]

theorem columnJ_spectral [IsFiniteMeasure (G t)] (A : A3 κ p τ) (hk : Measurable κ)
    (hc : ∀ᵐ x ∂volume, ContinuousAt κ x) (hp : 2 ≤ p) :
    columnJ (detProfile G κ) p t ≤ power2 τ (measureFT (G t)) :=
  (columnJ_detProfile_le G κ (zero_lt_two.trans_le hp) t).trans
    (convolutionEstimate (G t) A hk hc hp)

/-- The time exponent concerns the squared norm, before time integration. -/
def SpatialBound (D : ST d → ℝ) (p a : ℝ) :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t, 0 < t → columnJ D p t ≤ C * timePower a t

theorem spatialBound_of_power (hp : 0 < p) (hC : C ≠ ∞)
    (h : ∀ t, 0 < t → kPower G κ p t ≤ C * timePower b t) :
    SpatialBound (detProfile G κ) p (b * (p/2)⁻¹) := by
  have hh : 0 ≤ (p/2)⁻¹ := by positivity
  refine ⟨_,ENNReal.rpow_ne_top_of_nonneg hh hC,fun t ht =>
    (columnJ_detProfile_le _ _ hp _).trans ?_⟩
  rw [← timePower_pow,← ENNReal.mul_rpow_of_nonneg _ _ hh]
  exact ENNReal.rpow_le_rpow (h t ht) hh

end BJ2026
