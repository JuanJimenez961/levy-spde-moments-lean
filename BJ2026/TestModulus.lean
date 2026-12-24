module

public import BJ2026.SpectralConvolution
public import BJ2026.RegularDistribution

/-!
# Deterministic multipliers in the spectral representation of a stationary field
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
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Space d → Ω → ℝ}
  {G₁ : Space d → Ω → ℂ} {c₁ : ℝ}

def modulusLaw (μ : Measure (Space d)) (φ : Space d → ℂ) :=
  μ.withDensity (fun x => ‖φ x‖ₑ)

theorem Rapid.modulusLaw (b : Rapid μ φ) : RapidMeasure (BJ2026.modulusLaw μ φ) := by
  refine ⟨measurable_const,fun n => ?_⟩
  change Integrable _ (μ.withDensity (fun x => (‖φ x‖₊ : ℝ≥0∞)))
  rw [integrable_withDensity_iff_integrable_coe_smul b.meas.nnNorm]
  simpa only [smul_eq_mul,coe_nnNorm,norm_one,mul_one,mul_comm] using b.weight n

theorem modulus_integral (hm : Measurable φ) (g : Space d → ℂ) :
    (∫ y, g y * polarCoeff φ y ∂modulusLaw μ φ) = ∫ y, g y * φ y ∂μ := by
  rw [modulusLaw,integral_withDensity_eq_integral_toReal_smul hm.eNorm
    (ae_of_all _ fun y => eNorm_ne_top.lt_top)]
  simp only [toReal_eNorm,Complex.real_smul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [mul_comm,mul_assoc,polarCoeff_mul]

theorem SecondBound.polar (b : SecondBound P G₁ c₁) (hm : Measurable φ) :
    SecondBound P (fun y ω => G₁ y ω * polarCoeff φ y) c₁ := by
  have hp : Measurable (polarCoeff φ) := hm.div hm.norm.complex_ofReal
  have he (y) (ω) : ‖G₁ y ω * polarCoeff φ y‖^2 ≤ ‖G₁ y ω‖^2 := by
    rw [norm_mul,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (polarCoeff_bound _ _))
  have hi (y) : Integrable (fun ω => ‖G₁ y ω * polarCoeff φ y‖^2) P := by
    refine (b.sq y).mono' (((b.meas.comp measurable_prodMk_left).mul
      measurable_const).norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he y ω
  exact ⟨b.meas.mul (hp.comp measurable_fst),hi,fun y =>
    (integral_mono (hi y) (b.sq y) (he y)).trans (b.le y)⟩

theorem Stationary.test_rapid [IsFiniteMeasure P] (a : Stationary P Z g₀)
    (b : Rapid μ φ) :
    ∀ᵐ ω ∂P, Rapid μ (fun y => φ y * (Z y ω : ℂ)) := by
  let _ := b.modulusLaw.finite
  filter_upwards [a.rapid b.modulusLaw] with ω hω
  refine ⟨b.meas.mul (a.meas.comp measurable_prodMk_right).complex_ofReal,fun n => ?_⟩
  have hi := hω.weight n
  change Integrable _ (μ.withDensity (fun x => (‖φ x‖₊ : ℝ≥0∞))) at hi
  rw [integrable_withDensity_iff_integrable_coe_smul b.meas.nnNorm] at hi
  simpa only [smul_eq_mul,coe_nnNorm,norm_mul,complexify,mul_left_comm,mul_assoc,mul_comm] using hi

theorem frequency_energy_weighted [SFinite P] (b : Rapid μ φ)
    (a : Stationary P Z g₀) [IsFiniteMeasure τ] (hc : Spectrum g₀ τ) (ξ : Space d) :
    power2 P (fun ω => massFT μ (fun y => φ y * (Z y ω : ℂ)) ξ) =
      power2 τ (fun ζ => massFT μ φ (ξ+ζ)) := by
  let _ := b.modulusLaw.finite
  have he (y z : Space d) :
      (∫ ω, (modField Z ξ y ω * polarCoeff φ y) *
        conj (modField Z ξ z ω * polarCoeff φ z) ∂P) =
      ∫ ζ, (modPhase ξ y ζ * polarCoeff φ y) *
        conj (modPhase ξ z ζ * polarCoeff φ z) ∂τ := by
    simp only [map_mul,mul_mul_mul_comm (modField _ _ _ _) (polarCoeff _ _),
      mul_mul_mul_comm (modPhase _ _ _) (polarCoeff _ _),integral_mul_const,a.gram hc]
  have h₁ (ω : Ω) : (∫ y, modField Z ξ y ω * polarCoeff φ y ∂modulusLaw μ φ) =
      massFT μ (fun y => φ y * (Z y ω : ℂ)) ξ := by
    rw [modulus_integral b.meas (fun y => modField Z ξ y ω)]
    simp only [massFT,modField,mul_assoc,mul_comm (φ _)]
  have h₂ (ζ : Space d) : (∫ y, modPhase ξ y ζ * polarCoeff φ y ∂modulusLaw μ φ) =
      massFT μ φ (ξ+ζ) := modulus_integral b.meas (fun y => modPhase ξ y ζ)
  have hi := energy_of_gram (modulusLaw μ φ) ((a.mod ξ).polar b.meas)
    ((modPhase_bound τ ξ).polar b.meas) he
  simp_rw [h₁,h₂] at hi
  exact hi

end BJ2026
