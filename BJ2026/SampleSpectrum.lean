module

public import BJ2026.Correlation

/-!
# Fourier measures of square integrable random functions

For a space-time slice restricted to a compact spatial window we use
the push-forward of the squared transform against volume times probability.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Space d × Ω → ℂ}

def powerMeasure (P : Measure Ω) (F : Space d × Ω → ℂ) :=
  ((volume.prod P).withDensity (fun p => ‖F p‖ₑ ^ (2:ℝ))).map Prod.fst

theorem powerMeasure_finite (h₂ : MemLp F 2 (volume.prod P)) :
    IsFiniteMeasure (powerMeasure P F) := by
  let _ := isFiniteMeasure_withDensity (f := fun p => ‖F p‖ₑ ^ (2:ℝ))
    ((power2_finite h₂.aestronglyMeasurable).mpr h₂)
  exact Measure.isFiniteMeasure_map _ _

theorem powerMeasure_eq (hm : Measurable F) (r : Space d) :
    (∫ ξ, phase r ξ ∂powerMeasure P F) =
      ∫ p, phase r p.1 * ((‖F p‖^2 : ℝ) : ℂ) ∂volume.prod P := by
  have hp : Measurable (fun ξ => phase r ξ) := by
    have h0 : Measurable (fun ξ : Space d => (r,ξ)) := by fun_prop
    simpa only [Function.comp_def] using (phase_continuous (d := d)).measurable.comp h0
  rw [powerMeasure,integral_map measurable_fst.aemeasurable hp.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (hm.eNorm.pow_const _)
      (ae_of_all _ fun _ => ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by finiteness))]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp [Complex.real_smul,mul_comm]

def sampleFT (F : Space d × Ω → ℂ) (p : Space d × Ω) := 𝓕 (fun y => F (y,p.2)) p.1

theorem sampleFT_meas (hm : Measurable F) : Measurable (sampleFT F) := by
  have h : Measurable (fun p : (Space d × Ω) × Space d => phase p.2 p.1.1 * F (p.2,p.1.2)) :=
    (phase_continuous.measurable.comp (measurable_snd.prodMk measurable_fst.fst)).mul
      (hm.comp (measurable_snd.prodMk measurable_fst.snd))
  unfold sampleFT
  simp only [Real.fourier_eq,Circle.smul_def,smul_eq_mul]
  exact h.stronglyMeasurable.integral_prod_right'.measurable

variable [SFinite P]

theorem sampleFT_sq (hm : Measurable F) (h₁ : Integrable F (volume.prod P))
    (h₂ : MemLp F 2 (volume.prod P)) : MemLp (sampleFT F) 2 (volume.prod P) := by
  apply (power2_finite (sampleFT_meas hm).aestronglyMeasurable).mp
  have hi := (power2_finite hm.aestronglyMeasurable).mpr h₂
  apply ne_top_of_le_ne_top hi
  unfold power2
  rw [lintegral_prod_symm _ ((sampleFT_meas hm).eNorm.pow_const _).aemeasurable,
    lintegral_prod_symm _ (hm.eNorm.pow_const _).aemeasurable]
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [h₁.prod_left_ae] with ω hw
  exact (ft_weak hw).energy.symm

omit [SFinite P] in
theorem phase_power_integrable (hm : Measurable F) (h₂ : MemLp F 2 (volume.prod P))
    (r : Space d) :
    Integrable (fun p => phase r p.1 * ((‖F p‖^2 : ℝ) : ℂ)) (volume.prod P) := by
  have hb : Measurable (fun p : Space d × Ω => phase r p.1 * ((‖F p‖^2 : ℝ) : ℂ)) :=
    (phase_continuous.measurable.comp (measurable_const.prodMk measurable_fst)).mul
      (Complex.continuous_ofReal.measurable.comp (hm.norm.pow_const _))
  refine ((memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂).mono'
    hb.aestronglyMeasurable ?_
  filter_upwards with p
  simp

theorem corr_integrable (hm : Measurable F) (h₂ : MemLp F 2 (volume.prod P))
    (r : Space d) :
    Integrable (fun p => F (p.1-r,p.2) * conj (F p)) (volume.prod P) := by
  have hb : MemLp (fun p => conj (F p)) 2 (volume.prod P) :=
    h₂.mono (Complex.continuous_conj.measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun _ => (Complex.norm_conj _).le)
  exact (h₂.comp_measurePreserving ((measurePreserving_sub_right volume r).prod
    (MeasurePreserving.id P))).integrable_mul hb

theorem sampleFT_correlation (hm : Measurable F) (h₁ : Integrable F (volume.prod P))
    (h₂ : MemLp F 2 (volume.prod P)) (r : Space d) :
    (∫ ξ, phase r ξ ∂powerMeasure P (sampleFT F)) =
      ∫ x, ∫ ω, F (x-r,ω) * conj (F (x,ω)) ∂P ∂volume := by
  have hg := sampleFT_sq hm h₁ h₂
  have ht := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂
  rw [powerMeasure_eq (sampleFT_meas hm),
    integral_prod_symm _ (phase_power_integrable (sampleFT_meas hm) hg r),
    integral_integral_swap (f := fun x ω => F (x-r,ω) * conj (F (x,ω))) (corr_integrable hm h₂ r)]
  apply integral_congr_ae
  filter_upwards [h₁.prod_left_ae,ht.prod_left_ae] with ω hi hx
  exact correlation_formula hi ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hx) r

end BJ2026
