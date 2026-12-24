module

public import BJ2026.KernelSmear

/-!
# Fourier pairing for a regularized power kernel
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
variable {p q : ℝ}

theorem temperate_sigmaFinite (h : τ.HasTemperateGrowth) : SigmaFinite τ := by
  obtain ⟨n,hi⟩ := h.exists_integrable
  refine ⟨⟨⟨fun k : ℕ => {x | 1/((k:ℝ)+1) ≤ (1+‖x‖)^(-(n:ℝ))},fun _ => trivial,
    fun k => hi.measure_ge_lt_top (by positivity),?_⟩⟩⟩
  exact eq_univ_of_forall fun x => by
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < (1+‖x‖)^(-(n:ℝ)) by positivity)
    exact mem_iUnion.mpr ⟨k,hk.le⟩

variable {φ : 𝓢(Space d,ℂ)}

theorem A3.shift (a : A3 κ p τ) (r : Space d) (hφ : ∀ w, φ w = (‖φ w‖ : ℂ)) :
    (∫ ξ, phase r ξ * 𝓕⁻ φ ξ ∂τ).re =
      ∫ v, (powerKernel κ p v).toReal * ‖φ (v+r)‖ := by
  have h := a.test (𝓕⁻ (shiftTest r φ))
  simp only [fourier_fourierInv_eq,shiftTest_apply,inverse_shift] at h
  rw [← h]
  have he (v : Space d) : φ (v+r) * ((powerKernel κ p v).toReal : ℂ) =
      (((powerKernel κ p v).toReal * ‖φ (v+r)‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,← hφ,mul_comm]
  simp_rw [he]
  rw [integral_complex_ofReal,Complex.ofReal_re]

theorem A3.positive (a : A3 κ p τ) (r : Space d) (hφ : ∀ w, φ w = (‖φ w‖ : ℂ)) :
    0 ≤ (∫ ξ, phase r ξ * 𝓕⁻ φ ξ ∂τ).re := by
  rw [a.shift r hφ]
  exact integral_nonneg fun _ => by positivity

theorem A3.lift (a : A3 κ p τ) (r : Space d) (hφ : ∀ w, φ w = (‖φ w‖ : ℂ)) :
    (∫⁻ w, ‖φ w‖ₑ * powerKernel κ p (w-r)) =
      ENNReal.ofReal (∫ ξ, phase r ξ * 𝓕⁻ φ ξ ∂τ).re := by
  have hi : Integrable (fun v => (powerKernel κ p v).toReal * ‖φ (v+r)‖) := by
    simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg,shiftTest_apply] using
      a.kernel.test (shiftTest r φ)
  rw [a.shift r hφ,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity),
    ← lintegral_add_right_eq_self _ r]
  apply lintegral_congr_ae
  filter_upwards [a.finite] with v hv
  rw [add_sub_cancel_right,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hv,
    ofReal_norm,mul_comm]

def smoothingTest (φ : 𝓢(Space d,ℂ)) (b : Space d × Space d) (ξ : Space d) :=
  phase (b.1-b.2) ξ * 𝓕⁻ φ ξ

theorem smoothing_integrable (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (b : τ.HasTemperateGrowth) (φ : 𝓢(Space d,ℂ)) :
    Integrable (Function.uncurry (smoothingTest φ)) ((μ.prod μ).prod τ) := by
  let _ := b
  let _ := temperate_sigmaFinite b
  have hm : Measurable (Function.uncurry (smoothingTest φ)) :=
    (phase_continuous.measurable.comp ((measurable_fst.fst.sub
      measurable_fst.snd).prodMk measurable_snd)).mul
        ((𝓕⁻ φ).continuous.measurable.comp measurable_snd)
  refine ((𝓕⁻ φ).integrable.norm.comp_snd (μ.prod μ)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  change ‖phase (u.1.1-u.1.2) u.2 * 𝓕⁻ φ u.2‖ ≤ ‖𝓕⁻ φ u.2‖
  simp

theorem smoothing_average (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (φ : 𝓢(Space d,ℂ)) (ξ : Space d) :
    (∫ b, smoothingTest φ b ξ ∂μ.prod μ) =
      ((‖measureFT μ ξ‖^2 : ℝ) : ℂ) * 𝓕⁻ φ ξ := by
  have he (b : Space d × Space d) :
      phase (b.1-b.2) ξ = gramKernel phase b ξ := by
    rw [sub_eq_add_neg,phase_add,phase_neg,gramKernel]
  simp only [smoothingTest,he,integral_mul_const,gram_average,measureFT,massFT,mul_one]

end BJ2026
