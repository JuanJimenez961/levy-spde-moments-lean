module

public import BJ2026.Criterion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The zero-test counterexample to (24) on journal page 1924
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

/-- The Lévy measure with density z⁻⁴ restricted to z > 1. -/
def tailMarks : Measure ℝ := (volume.restrict (Ioi (1:ℝ))).withDensity
  (fun z => ENNReal.ofReal (z^(-4:ℝ)))

private theorem tail_nonneg (p : ℝ) :
    0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] (fun x : ℝ => x^p) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact Real.rpow_nonneg (zero_le_one.trans (le_of_lt hx)) _

theorem tailMarks_moment (p : ℝ) :
    markMoment tailMarks p =
      ∫⁻ x : ℝ in Ioi 1, ENNReal.ofReal (x^(p-4)) := by
  rw [markMoment,moment,tailMarks,lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun x : ℝ => ENNReal.ofReal (x^(-4:ℝ))) from
      (measurable_id.pow_const (-4:ℝ)).ennreal_ofReal) (measurable_id.eNorm.pow_const p)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := zero_lt_one.trans hx
  simp only [Pi.mul_apply,id_eq,Real.eNorm_of_nonneg hx'.le,ENNReal.ofReal_rpow_of_pos hx']
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx'.le _),← Real.rpow_add hx',show -4+p=p-4 by ring]

theorem tailMarks_second : markMoment tailMarks 2 = 1 := by
  have h : (2:ℝ)-4 < -1 := by norm_num
  rw [tailMarks_moment,← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt h zero_lt_one) (tail_nonneg _),
    integral_Ioi_rpow_of_lt h zero_lt_one]
  norm_num

theorem tailMarks_third : markMoment tailMarks 3 = ∞ := by
  rw [tailMarks_moment]
  by_contra hn
  have hi : IntegrableOn (fun x : ℝ => x^((3:ℝ)-4)) (Ioi 1) :=
    ⟨(measurable_id.pow_const ((3:ℝ)-4)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (tail_nonneg _)).mpr (lt_top_iff_ne_top.mpr hn)⟩
  have h := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hi
  norm_num at h

instance : IsFiniteMeasure tailMarks := by
  constructor
  have h : (0:ℝ)-4 < -1 := by norm_num
  have eq := tailMarks_moment 0
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt h zero_lt_one) (tail_nonneg _)] at eq
  simp only [markMoment,moment,ENNReal.rpow_zero,lintegral_const,one_mul] at eq
  rw [eq]
  exact ENNReal.ofReal_lt_top

theorem tailMarks_levy : tailMarks {0} = 0 ∧ jumpMoment tailMarks 2 1 ≠ ∞ := by
  refine ⟨(withDensity_absolutelyContinuous _ _) ?_,?_⟩
  · exact le_zero_iff.mp ((Measure.restrict_le_self _).trans_eq (measure_singleton (0:ℝ)))
  · exact ne_top_of_le_ne_top (tailMarks_second.trans_ne ENNReal.one_ne_top)
      (lintegral_mono fun z => ENNReal.rpow_le_rpow (min_le_right _ _) (by norm_num))

theorem zero_test_counterexample {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} (hw : ξ.White) (hν : ξ.ν = tailMarks) :
    ξ.variance = 1 ∧ markMoment ξ.ν 3 = ∞ ∧
      ∃ I, ξ.IsIntegral (deterministic (0 : ST d → ℝ)) I ∧
        I =ᵐ[P] 0 ∧ moment P 3 I = 0 := by
  refine ⟨by rw [variance_eq,hν,tailMarks_second],by rw [hν,tailMarks_third],?_⟩
  obtain ⟨I,_,hI,_⟩ := hw.exists_integral (ξ.deterministic_predictable
    (measurable_zero : Measurable (0 : ST d → ℝ))) (ξ.deterministic_energy MemLp.zero)
  have hzero := det_integral_zero hw measurable_zero MemLp.zero hI (.inl EventuallyEq.rfl)
  have hi := hw.memLp (ξ.deterministic_predictable measurable_zero)
    (ξ.deterministic_energy MemLp.zero) hI
  exact ⟨I,hI,hzero,(moment_eq_zero_iff (by norm_num) hi.aemeasurable).mpr hzero⟩

end BJ2026
