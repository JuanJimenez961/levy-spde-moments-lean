module

public import BJ2026.SpectralEnergy

/-!
# Second moments of integrals from their two-point functions

This is used at each frequency in Theorem 3.2. Both the input measure
and the auxiliary spectral measure may be singular.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped ComplexConjugate
variable {A Ω Ψ : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ} {μ : Measure A}
    {F : A → Ω → ℂ} {G : A → Ψ → ℂ} {C D : ℝ}

structure SecondBound (P : Measure Ω) (F : A → Ω → ℂ) (C : ℝ) : Prop where
  meas : Measurable (Function.uncurry F)
  sq (x : A) : Integrable (fun ω => ‖F x ω‖^2) P
  le (x : A) : (∫ ω, ‖F x ω‖^2 ∂P) ≤ C

def gramKernel (F : A → Ω → ℂ) (p : A × A) (ω : Ω) := F p.1 ω * conj (F p.2 ω)

theorem SecondBound.gram_meas (hf : SecondBound P F C) :
    Measurable (Function.uncurry (gramKernel F)) :=
  (hf.meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (Complex.continuous_conj.measurable.comp
      (hf.meas.comp (measurable_fst.snd.prodMk measurable_snd)))

omit [MeasurableSpace A] [MeasurableSpace Ω] in
theorem gram_norm (F : A → Ω → ℂ) (p : A × A) (ω : Ω) :
    ‖gramKernel F p ω‖ ≤ ‖F p.1 ω‖^2 + ‖F p.2 ω‖^2 := by
  rw [gramKernel,norm_mul,Complex.norm_conj]
  nlinarith [sq_nonneg (‖F p.1 ω‖ - ‖F p.2 ω‖)]

theorem SecondBound.gram_finite (hf : SecondBound P F C) (p : A × A) :
    Integrable (gramKernel F p) P :=
  ((hf.sq p.1).add (hf.sq p.2)).mono' (hf.gram_meas.comp
    measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ (gram_norm F p))

variable [IsFiniteMeasure μ] [SFinite P] [SFinite Q]

theorem SecondBound.gram_prod (μ : Measure A) [IsFiniteMeasure μ] (hf : SecondBound P F C) :
    Integrable (Function.uncurry (gramKernel F)) ((μ.prod μ).prod P) := by
  apply (integrable_prod_iff hf.gram_meas.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ hf.gram_finite,(integrable_const (C+C)).mono'
    hf.gram_meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards with p
  change ‖∫ ω, ‖gramKernel F p ω‖ ∂P‖ ≤ C+C
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine (integral_mono (hf.gram_finite p).norm ((hf.sq p.1).add (hf.sq p.2))
    (gram_norm F p)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hf.sq p.1) (hf.sq p.2)]
  exact add_le_add (hf.le _) (hf.le _)

omit [MeasurableSpace Ω] in
theorem gram_average (μ : Measure A) [IsFiniteMeasure μ] (F : A → Ω → ℂ) (ω : Ω) :
    (∫ p, gramKernel F p ω ∂μ.prod μ) = ((‖∫ y, F y ω ∂μ‖^2 : ℝ) : ℂ) := by
  unfold gramKernel
  rw [integral_prod_mul (fun x => F x ω) (fun y => conj (F y ω)),integral_conj,
    Complex.mul_conj',Complex.ofReal_pow]

theorem SecondBound.mean_energy (μ : Measure A) [IsFiniteMeasure μ] (hf : SecondBound P F C) :
    power2 P (fun ω => ∫ x, F x ω ∂μ) =
      ENNReal.ofReal (∫ p, ∫ ω, gramKernel F p ω ∂P ∂μ.prod μ).re := by
  have hi := hf.gram_prod μ
  rw [integral_integral_swap hi]
  simp_rw [gram_average μ F,integral_complex_ofReal,Complex.ofReal_re]
  have hm : Measurable (fun ω => ∫ x, F x ω ∂μ) :=
    hf.meas.stronglyMeasurable.integral_prod_left'.measurable
  apply power2_eq_integral
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have he := hi.integral_prod_right.norm
  simp only [Function.uncurry_apply_pair,gram_average μ F,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at he
  exact he

theorem energy_of_gram (μ : Measure A) [IsFiniteMeasure μ]
    (hf : SecondBound P F C) (hg : SecondBound Q G D)
    (he : ∀ y z, (∫ ω, F y ω * conj (F z ω) ∂P) = ∫ ω, G y ω * conj (G z ω) ∂Q) :
    power2 P (fun ω => ∫ x, F x ω ∂μ) = power2 Q (fun ω => ∫ x, G x ω ∂μ) := by
  rw [hf.mean_energy μ,hg.mean_energy μ]
  simp only [gramKernel,he]

end BJ2026
