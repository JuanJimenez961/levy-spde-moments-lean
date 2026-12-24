module

public import BJ2026.Mellin

/-!
# Fourier transformation under a positive mixture on the time axis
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

variable {w : ℝ → ℝ≥0∞} {k : ℝ → Space d → ℝ} {g : Space d → ℝ}

def mixture (w : ℝ → ℝ≥0∞) (k : ℝ → Space d → ℝ) (x : Space d) :=
  ∫⁻ t, w t * ‖k t x‖ₑ ∂dt

theorem mixture_meas (hw : Measurable w) (hk : Measurable (Function.uncurry k)) :
    Measurable (mixture w k) :=
  ((hw.comp measurable_fst).mul hk.eNorm).lintegral_prod_left'

theorem mixture_swap (hw : Measurable w) (hk : Measurable (Function.uncurry k))
    {U : Space d → ℝ≥0∞} (hU : Measurable U) :
    (∫⁻ x, U x * mixture w k x) = ∫⁻ t, w t * (∫⁻ x, U x * ‖k t x‖ₑ) ∂dt := by
  have hm (x) : Measurable (fun t => w t * ‖k t x‖ₑ) :=
    hw.mul (hk.comp measurable_prodMk_right).eNorm
  have h' : Measurable (Function.uncurry fun x t => U x * (w t * ‖k t x‖ₑ)) :=
    (hU.comp measurable_fst).mul ((hw.comp measurable_snd).mul (hk.comp measurable_swap).eNorm)
  simp_rw [mixture,← lintegral_const_mul _ (hm _)]
  rw [lintegral_lintegral_swap h'.aemeasurable]
  apply lintegral_congr
  intro t
  have h'' : Measurable (fun x => U x * ‖k t x‖ₑ) :=
    hU.mul (hk.comp measurable_prodMk_left).eNorm
  rw [← lintegral_const_mul _ h'']
  exact lintegral_congr fun _ => mul_left_comm _ _ _

theorem mixture_mass (hw : Measurable w) (hk : Measurable (Function.uncurry k)) :
    (∫⁻ x, mixture w k x) = ∫⁻ t, w t * (∫⁻ x, ‖k t x‖ₑ) ∂dt := by
  simpa only [one_mul] using mixture_swap hw hk (measurable_const (a := (1:ℝ≥0∞)))

theorem mixture_real (hw : Measurable w) (hf : ∀ᵐ t ∂dt, w t ≠ ∞)
    (hk : Measurable (Function.uncurry k)) (hn : ∀ t, 0 < t → ∀ x, 0 ≤ k t x)
    (x : Space d) :
    (mixture w k x).toReal = ∫ t, (w t).toReal * k t x ∂dt := by
  have hm : Measurable (fun t => w t * ‖k t x‖ₑ) :=
    hw.mul (hk.comp measurable_prodMk_right).eNorm
  rw [mixture,← integral_toReal hm.aemeasurable
    (hf.mono fun t ht => (ENNReal.mul_ne_top ht eNorm_ne_top).lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [ENNReal.toReal_mul,Real.eNorm_of_nonneg (hn _ ht _),ENNReal.toReal_ofReal (hn _ ht _)]

theorem mixture_test (hw : Measurable w) (hf : ∀ᵐ t ∂dt, w t ≠ ∞)
    (hk : Measurable (Function.uncurry k)) (hn : ∀ t, 0 < t → ∀ x, 0 ≤ k t x)
    (hu : ∀ x, 0 ≤ κ x) (he : ∀ᵐ x ∂volume, mixture w k x = ‖κ x‖ₑ)
    {φ : Space d → ℂ} (hφ : Measurable φ) (hi : Integrable (fun x => ‖κ x‖ * ‖φ x‖)) :
    (∫ x, φ x * (κ x : ℂ)) =
      ∫ t, ((w t).toReal : ℂ) * (∫ x, φ x * (k t x : ℂ)) ∂dt := by
  let V (x : Space d) (t : ℝ) := φ x * (((w t).toReal : ℂ) * (k t x : ℂ))
  have hm : Measurable (Function.uncurry V) :=
    (hφ.comp measurable_fst).mul
      ((Complex.continuous_ofReal.measurable.comp (hw.ennreal_toReal.comp measurable_snd)).mul
        (Complex.continuous_ofReal.measurable.comp (hk.comp measurable_swap)))
  have H : Integrable (Function.uncurry V) (volume.prod dt) := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [HasFiniteIntegral,lintegral_prod _ hm.eNorm.aemeasurable]
    refine lt_of_le_of_lt (b := ∫⁻ x, ‖φ x‖ₑ * mixture w k x) ?_ ?_
    · apply lintegral_mono
      intro x
      have h' : Measurable (fun t => w t * ‖k t x‖ₑ) :=
        hw.mul (hk.comp measurable_prodMk_right).eNorm
      dsimp only
      rw [mixture,← lintegral_const_mul _ h']
      apply lintegral_mono
      intro t
      simp only [Function.uncurry_apply_pair,V,eNorm_mul,eNorm_complex_ofReal,
        Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_right (mul_le_mul_left ENNReal.ofReal_toReal_le _) _
    · apply Eq.trans_lt _ hi.hasFiniteIntegral
      apply lintegral_congr_ae
      filter_upwards [he] with x hx
      rw [hx,eNorm_mul,Real.eNorm_of_nonneg (norm_nonneg _),
        Real.eNorm_of_nonneg (norm_nonneg _),ofReal_norm,ofReal_norm,mul_comm]
  calc
    _ = ∫ x, ∫ t, V x t ∂dt := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      have e := mixture_real hw hf hk hn x
      rw [hx,Real.eNorm_of_nonneg (hu x),ENNReal.toReal_ofReal (hu x)] at e
      rw [e,← integral_complex_ofReal,← integral_const_mul]
      simp only [V,Complex.ofReal_mul]
    _ = _ := by
      rw [integral_integral_swap H]
      apply integral_congr_ae
      filter_upwards with t
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

end BJ2026
