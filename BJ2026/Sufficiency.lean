module

public import BJ2026.LinearColumn
public import BJ2026.KernelSemigroup

/-!
# Remark 7. Sufficient conditions and the failure of the reverse inference
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {κ : Space d → ℝ} {S : Kernel ℝ (Space d)} [IsSFiniteKernel S]
    {p q t T : ℝ} {I : Ω → ℝ}

variable {D : ST d → ℝ} {V : LevyIntegration.Field d Ω} {J : ℝ → ℝ≥0∞} {α : ℝ}

def columnJ (D : ST d → ℝ) (p s : ℝ) := columnPower D p s ^ (p/2)⁻¹

theorem columnJ_power (D : ST d → ℝ) (hp : 0 < p) (s : ℝ) :
    columnJ D p s ^ (p/2) = columnPower D p s := by
  rw [columnJ,← ENNReal.rpow_mul,inv_mul_cancel₀ (by positivity),ENNReal.rpow_one]

theorem columnMoment_le (hp : 0 < p) (hJ : ∀ᵐ s ∂during t, columnJ D p s ≤ J s) :
    columnMoment D p t ≤ ∫⁻ s, J s ^ (p/2) ∂during t := by
  refine lintegral_mono_ae (hJ.mono fun s hs => ?_)
  rw [← columnJ_power D hp]
  exact ENNReal.rpow_le_rpow hs (by positivity)

theorem LinearSolution.sufficient (s : LinearSolution ξ D V) (hw : ξ.White)
    (b : LocalColumn D) (ht : 0 < t) (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hJ : ∀ᵐ r ∂during t, columnJ D p r ≤ J r)
    (hF : (∫⁻ r, J r ^ (p/2) ∂during t) ≠ ∞) :
    maxMoment P p V t ≠ ∞ := by
  have hp' : 0 < p := zero_lt_two.trans_le hp
  have h := ne_top_of_le_ne_top hF (columnMoment_le hp' hJ)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (rosConstant_finite hw hp hm)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) (b.finite t ht),h⟩))
    (s.bound hw b hp t)

/-- The right side of the Bessel estimate at p = d = 2 has a divergent
time integral. This is the borderline power s⁻¹. -/
theorem heat_two_diverges :
    (∫⁻ s, moment volume 2 (heat 2 s) ∂during 1) = ∞ := by
  have hc : heatConstant 2 2 ≠ 0 := by unfold heatConstant; positivity
  have he : ∀ᵐ s ∂during 1, moment volume 2 (heat 2 s) =
      heatConstant 2 2 * timePower (-1) s := by
    filter_upwards [during_mem 1] with s hs
    rw [heat_power 2 zero_lt_two hs.1]
    norm_num [timePower]
  have hd := not_not.mp (mt (timePower_interval_iff (-1)).mp (lt_irrefl _))
  rw [lintegral_congr_ae he,lintegral_const_mul _ (timePower_meas _),hd,ENNReal.mul_top hc]

theorem bessel_square (d : ℕ) (ha : 0 < α) :
    moment volume 2 (bessel d (α/2)) = besselE d α 0 := by
  rw [← bessel_auto ha]
  simp only [moment,auto,add_zero,ENNReal.rpow_two,sq]

/-- Already for an integrable square of the Bessel factor, the majorant
in Theorem 4.1(c) can diverge while the exact integral stays finite. -/
theorem divergent_majorant (ha : 2 < α) :
    (∀ᵐ s ∂during 1, kPower (heatG 2) (bessel 2 (α/2)) 2 s ≤
        moment volume 2 (heat 2 s)) ∧
      (∫⁻ s, moment volume 2 (heat 2 s) ∂during 1) = ∞ ∧
      kernelMoment (heatG 2) (bessel 2 (α/2)) 2 1 ≠ ∞ := by
  have hp := zero_lt_two.trans ha
  refine ⟨?_,heat_two_diverges,?_⟩
  · filter_upwards [during_mem 1] with s hs
    exact kPower_bessel (by positivity) (by norm_num)
      (heat_continuous 2 s).measurable.eNorm (heatG_apply 2 hs.1)
  have hf := (bessel_origin 2 hp).mpr (by simpa using ha)
  have : IsFiniteMeasure (during 1) := by unfold during; infer_instance
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hf (measure_ne_top (during 1) univ)) ?_
  rw [← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [during_mem 1] with s hs
  have h := kPower_mass (heatG 2) (bessel_meas 2 (α/2)) (show (1:ℝ) ≤ 2 by norm_num) s
  rwa [heatG_mass _ hs.1,ENNReal.one_rpow,one_mul,bessel_square _ hp] at h

end BJ2026
