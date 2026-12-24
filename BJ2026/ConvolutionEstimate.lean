module

public import BJ2026.PowerSpectrum

/-!
# Theorem 4.1(a). Spectral bound including spatial measures singular to volume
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

theorem A3.test_energy (a : A3 κ p τ) (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hk : Measurable κ) {φ : 𝓢(Space d,ℂ)} (hφ : ∀ w, φ w = (‖φ w‖ : ℂ))
    (hi : (∫ w, ‖φ w‖) = 1) :
    (∫⁻ w, ‖φ w‖ₑ * pairMass μ (powerKernel κ p) w) ≤ power2 τ (measureFT μ) := by
  let _ := temperate_sigmaFinite a.spectrum
  have hj := smoothing_integrable μ a.spectrum φ
  have hl : Integrable (fun b => ∫ ξ, smoothingTest φ b ξ ∂τ) (μ.prod μ) :=
    hj.integral_prod_left
  have he (w : Space d) : ‖φ w‖ₑ * pairMass μ (powerKernel κ p) w =
      ∫⁻ b, ‖φ w‖ₑ * powerKernel κ p (w-(b.1-b.2)) ∂μ.prod μ :=
    (lintegral_const_mul _ (show Measurable (fun b : Space d × Space d =>
      powerKernel κ p (w-(b.1-b.2))) from (powerKernel_meas hk p).comp
        (measurable_const.sub (measurable_fst.sub measurable_snd)))).symm
  have hm : Measurable (Function.uncurry fun w (b : Space d × Space d) =>
      ‖φ w‖ₑ * powerKernel κ p (w-(b.1-b.2))) :=
    (φ.continuous.measurable.comp measurable_fst).eNorm.mul ((powerKernel_meas hk p).comp
      (measurable_fst.sub (measurable_snd.fst.sub measurable_snd.snd)))
  have hn : ∀ᵐ b ∂μ.prod μ, 0 ≤ RCLike.re (∫ ξ, smoothingTest φ b ξ ∂τ) :=
    ae_of_all _ fun b => a.positive _ hφ
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [a.lift _ hφ]
  change (∫⁻ b, ENNReal.ofReal (RCLike.re (∫ ξ, smoothingTest φ b ξ ∂τ)) ∂μ.prod μ) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hl.re hn,integral_re hl,integral_integral_swap hj]
  simp_rw [smoothing_average]
  refine le_trans (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)) ?_
  rw [ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ξ => ?_)
  rw [eNorm_mul,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ENNReal.rpow_two]
  exact mul_le_of_le_one_right' (by
    rw [← ofReal_norm,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (smallBump_bound hi ξ))

theorem pairMass_bound {K : Space d → ℝ≥0∞} {C : ℝ≥0∞} (μ : Measure (Space d))
    (hl : LowerSemicontinuous K)
    (hb : ∀ φ : 𝓢(Space d,ℂ), (∀ w, φ w = (‖φ w‖ : ℂ)) →
      (∫ w, ‖φ w‖) = 1 → (∫⁻ w, ‖φ w‖ₑ * pairMass μ K w) ≤ C) :
    pairMass μ K 0 ≤ C := by
  apply le_of_forall_lt
  intro c hc
  obtain ⟨b,hb',hb''⟩ := exists_between hc
  have he := lowerSemicontinuousAt_iff.mp (pairMass_lsc μ hl 0) b hb''
  obtain ⟨φ,hφ,hi,hU⟩ := smallBump (U := {w | b < pairMass μ K w}) he
  have h1 : (∫⁻ w, ‖φ w‖ₑ) = 1 := by
    simp_rw [← ofReal_norm]
    rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable.norm
      (ae_of_all _ fun _ => norm_nonneg _),hi,ENNReal.ofReal_one]
  refine hb'.trans_le (le_trans ?_ (hb φ hφ hi))
  calc
    b = (∫⁻ w, ‖φ w‖ₑ) * b := by rw [h1,one_mul]
    _ ≤ _ := by
      rw [← lintegral_mul_const _ φ.continuous.measurable.eNorm]
      refine lintegral_mono fun w => ?_
      by_cases h : φ w = 0
      · simp [h]
      · exact mul_le_mul_right (le_of_lt (hU h)) _

/-- Theorem 4.1(a) for a nonnegative measure. Extended energies avoid
any additional integrability requirement on the right. -/
theorem convolutionEstimate (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (a : A3 κ p τ) (hk : Measurable κ) (hc : ∀ᵐ x ∂volume, ContinuousAt κ x)
    (hp : 2 ≤ p) :
    (∫⁻ w, (∫⁻ y, ‖κ (w-y)‖ₑ ∂μ) ^ p) ^ (p/2)⁻¹ ≤ power2 τ (measureFT μ) := by
  refine (powerKernel_bound μ hk hp).trans ?_
  rw [← pairMass_zero μ (powerKernel_meas hk p)]
  exact pairMass_bound μ (powerKernel_lsc hk hc (by linarith : 0 ≤ p))
    (fun _ => a.test_energy μ hk)

end BJ2026
