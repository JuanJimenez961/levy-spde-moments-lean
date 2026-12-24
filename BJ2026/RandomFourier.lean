module

public import BJ2026.Stationary

/-!
# The distributional Fourier transform of a random measure

Uniform second moments give all necessary polynomial moments on a
single event of probability one. No regularity of the sample paths is used.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Space d → Ω → ℝ}
    {g : Space d → ℝ} {τ μ : Measure (Space d)}

def RapidMeasure (μ : Measure (Space d)) := Rapid μ (fun _ => 1)

theorem RapidMeasure.integrable (b : RapidMeasure μ) (n : ℕ) : Integrable (wt n) μ := by
  simpa only [norm_one,mul_one] using Rapid.weight b n

theorem RapidMeasure.finite (b : RapidMeasure μ) : IsFiniteMeasure μ := by
  have e := b.integrable 0
  unfold wt at e
  simp only [pow_zero] at e
  exact (integrable_const_iff.mp e).resolve_left one_ne_zero

variable [SFinite μ] [IsFiniteMeasure P]

omit [SFinite μ] in
theorem Stationary.weighted (a : Stationary P Z g) (b : RapidMeasure μ) (n : ℕ) :
    Integrable (fun p : Space d × Ω => wt n p.1 * ‖Z p.1 p.2‖^2) (μ.prod P) := by
  have hm : Measurable (fun p : Space d × Ω => wt n p.1 * ‖Z p.1 p.2‖^2) :=
    ((wt_continuous _).measurable.comp measurable_fst).mul (a.meas.norm.pow_const _)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun y =>
    ((memLp_two_iff_integrable_sq_norm (a.sq y).aestronglyMeasurable).mp (a.sq y)).const_mul
      (wt n y),?_⟩
  simp only [Real.norm_of_nonneg (mul_nonneg (wt_pos _ _).le (sq_nonneg _)),integral_const_mul,
    a.diagonal]
  exact (b.integrable n).mul_const _

theorem Stationary.rapid (a : Stationary P Z g) (b : RapidMeasure μ) :
    ∀ᵐ ω ∂P, Rapid μ (complexify (fun y => Z y ω)) := by
  have hmeas (ω) : Measurable (complexify (fun y => Z y ω)) :=
    Complex.continuous_ofReal.measurable.comp (a.meas.comp measurable_prodMk_right)
  filter_upwards [ae_all_iff.mpr (fun n => (a.weighted b n).prod_left_ae)] with ω hω
  refine ⟨hmeas ω,fun n => ?_⟩
  refine ((b.integrable n).add (hω n)).mono'
    ((wt_continuous _).measurable.mul (hmeas ω).norm).aestronglyMeasurable ?_
  filter_upwards with y
  change ‖wt n y * ‖(Z y ω : ℂ)‖‖ ≤ wt n y + wt n y * ‖Z y ω‖ ^ 2
  rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (wt_pos _ _).le (norm_nonneg _)),
    ← mul_one_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖Z y ω‖ - 1)]) (wt_pos _ _).le

def randomFT (μ : Measure (Space d)) (Z : Space d → Ω → ℝ) (ξ : Space d) (ω : Ω) :=
  massFT μ (complexify (fun y => Z y ω)) ξ

omit [IsFiniteMeasure P] in
theorem randomFT_meas (hz : Measurable (Function.uncurry Z)) :
    Measurable (Function.uncurry (randomFT μ Z)) := by
  have hm : Measurable (fun p : (Space d × Ω) × Space d =>
      phase p.2 p.1.1 * (Z p.2 p.1.2 : ℂ)) :=
    (phase_continuous.measurable.comp (measurable_snd.prodMk measurable_fst.fst)).mul
      (Complex.continuous_ofReal.measurable.comp (hz.comp (measurable_snd.prodMk
        measurable_fst.snd)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

variable {κ : Space d → ℝ} {h : Space d → ℂ}

theorem power2_swap (P : Measure Ω) [SFinite P]
    {U : Space d → Ω → ℂ} (hu : Measurable (Function.uncurry U)) (hh : Measurable h) :
    (∫⁻ ω, power2 volume (fun ξ => U ξ ω * h ξ) ∂P) =
      ∫⁻ ξ, power2 P (U ξ) * ‖h ξ‖ₑ ^ (2:ℝ) := by
  have hm : Measurable (Function.uncurry (fun ξ ω => ‖U ξ ω * h ξ‖ₑ ^ (2:ℝ))) :=
    (hu.mul (hh.comp measurable_fst)).eNorm.pow_const _
  apply (lintegral_lintegral_swap hm.aemeasurable).symm.trans
  refine lintegral_congr fun ξ => ?_
  have hξ : Measurable (U ξ) := hu.comp measurable_prodMk_left
  simp only [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact lintegral_mul_const _ (hξ.eNorm.pow_const _)

theorem Stationary.spatial (a : Stationary P Z g) (b : RapidMeasure μ)
    (hk : SpectralPair κ h) :
    (∫⁻ ω, BJ2026.moment volume 2 (spConv κ μ (fun y => Z y ω)) ∂P) =
      ∫⁻ ξ, power2 P (randomFT μ Z ξ) * ‖h ξ‖ₑ ^ (2:ℝ) := by
  rw [← power2_swap P (randomFT_meas (μ := μ) a.meas) hk.symbol.1]
  apply lintegral_congr_ae
  filter_upwards [a.rapid b] with ω hw
  simp only [randomFT]
  exact real_spectral_energy hk hw

end BJ2026
