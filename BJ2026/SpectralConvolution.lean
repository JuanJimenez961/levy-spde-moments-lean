module

public import BJ2026.WeightedSpectrum
public import BJ2026.Isometry

/-!
# The time-dependent spectral measure of the product covariance
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

variable {τ ν : Measure (Space d)} {g₀ : Space d → ℝ} {n : ℕ} {u₀ : 𝓢(Space d,ℂ)}

theorem spectral_conv_test (A : A1 κ h f) [IsFiniteMeasure τ] (hc : Spectrum g₀ τ)
    (u : 𝓢(Space d,ℂ)) :
    (∫ ξ, u ξ ∂(spectralLaw h).conv τ) =
      ∫ x, 𝓕 u x * ((f x * g₀ x : ℝ) : ℂ) := by
  let _ := temperate_sigmaFinite (spectralLaw_tempered A)
  let _ := spectral_conv_tempered A τ
  have hi : Integrable (fun p : Space d × Space d => u (p.1+p.2)) ((spectralLaw h).prod τ) :=
    (u.integrable (μ := (spectralLaw h).conv τ)).comp_measurable measurable_add
  let F (y x : Space d) := conj (phase x y) * 𝓕 u x * (f x : ℂ)
  have hm : Measurable (Function.uncurry F) :=
    ((Complex.continuous_conj.measurable.comp (phase_continuous.measurable.comp measurable_swap)).mul
      ((𝓕 u).continuous.measurable.comp measurable_snd)).mul
        (A.c.kernel.1.complex_ofReal.comp measurable_snd)
  have hf : Integrable (Function.uncurry F) (τ.prod volume) := by
    refine ((A.c.kernel.ofReal.mul_test (𝓕 u)).comp_snd τ).mono hm.aestronglyMeasurable ?_
    filter_upwards with p
    simp [F,Function.uncurry,mul_comm]
  rw [Measure.conv,integral_map measurable_add.aemeasurable u.continuous.aestronglyMeasurable,
    integral_prod_symm _ hi]
  simp_rw [spectral_translate A]
  rw [integral_integral_swap (f := F) hf]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [F,integral_mul_const,integral_conj,hc x,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

theorem twistedPower_conv [SFinite μ] [SFinite τ] (hh : Measurable h) :
    twistedPower μ h τ = power2 ((spectralLaw h).conv τ) (measureFT μ) := by
  have hm : Measurable (fun p : Space d × Space d => ‖measureFT μ (p.1+p.2)‖ₑ ^ (2:ℝ)) :=
    (measureFT_meas.comp (measurable_fst.add measurable_snd)).eNorm.pow_const _
  rw [power2,Measure.lintegral_conv (measureFT_meas.eNorm.pow_const (2:ℝ)),spectralLaw,
    lintegral_withDensity_eq_lintegral_mul _ (symbolDensity_meas hh)
      (hm.lintegral_prod_right' (ν := τ))]
  exact lintegral_congr fun x => mul_comm _ _

/-- Integrating a fixed Borel test against a convolution with a finite kernel
is measurable even if the masses of that kernel are not uniformly bounded. -/
theorem conv_kernel_meas [SFinite μ] (σ : Kernel ℝ (Space d))
    (hs : ∀ s, IsFiniteMeasure (σ s)) :
    Measurable (fun s => μ.conv (σ s)) := by
  apply Measure.measurable_of_measurable_coe
  intro E he
  let F (x : Space d) := ∫⁻ y, E.indicator (fun _ => (1:ℝ≥0∞)) (x+y) ∂μ
  have hm : Measurable F :=
    ((measurable_const.indicator he).comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  have h (s : ℝ) : μ.conv (σ s) E = ∫⁻ x, F x ∂σ s := by
    let _ := hs s
    rw [Measure.conv_comm,← lintegral_indicator_one he,Measure.lintegral_conv
      (measurable_one.indicator he)]
    rfl
  simp_rw [h]
  exact (Measure.measurable_lintegral hm).comp σ.measurable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : LevyIntegration.Field d Ω}
  {gT : ℝ → Space d → ℝ}

/-- The Bochner kernel, its convolution with the original spectral measure,
and the spectral identity for the uncentered weighted covariance. -/
theorem HypothesisA.productSpectrum [IsFiniteMeasure P] (a : HypothesisA P Z gT)
    (hz : Measurable Z) (A : A1 κ h f) :
    ∃ σ ρ : Kernel ℝ (Space d), (∀ s, IsFiniteMeasure (σ s)) ∧
      (∀ s, ρ s = (spectralLaw h).conv (σ s)) ∧ (∀ s, (ρ s).HasTemperateGrowth) ∧
      ∀ᵐ s ∂dt, Spectrum (gT s) (σ s) ∧ ∀ u : 𝓢(Space d,ℂ),
        (∫ ξ, u ξ ∂ρ s) = ∫ x, 𝓕 u x * ((f x * gT s x : ℝ) : ℂ) := by
  let _ := temperate_sigmaFinite (spectralLaw_tempered A)
  obtain ⟨σ,hs,hσ⟩ := a.spectralKernel hz
  let ρ : Kernel ℝ (Space d) := ⟨_,conv_kernel_meas (μ := spectralLaw h) σ hs⟩
  refine ⟨σ,ρ,hs,fun _ => rfl,fun s => ?_,?_⟩
  · let _ := hs s
    exact spectral_conv_tempered A _
  filter_upwards [hσ] with s he
  let _ := hs s
  exact ⟨he,spectral_conv_test A he⟩

end BJ2026
