module

public import BJ2026.SpectralKernel

/-!
# Theorem 3.2 with the spectral kernel derived from Hypothesis A

The deterministic time window is included in the kernel S, for instance
by taking S equal to zero outside (0,t].
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {S : Kernel ℝ (Space d)}
    {h : Space d → ℂ} {g : ℝ → Space d → ℝ} {τ : ℝ → Measure (Space d)}

variable [IsSFiniteKernel S]

theorem spectralIsometry (hw : ξ.White) (hz : ξ.Predictable Z)
    (a : HypothesisA P Z g) (b : ∀ᵐ s ∂dt, RapidMeasure (S s))
    (hk : SpectralPair κ h) (hp : ∀ x, 0 ≤ κ x)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hu : ∀ᵐ s ∂dt, covarianceAtZero P Z s ≤ C)
    (he : (∫⁻ s, spectralPower (S s) h ∂dt) ≠ ∞) :
    totalKernel S κ 2 ≠ ∞ ∧ LiftDomain ξ S κ Z ∧
    ∃ τ : Kernel ℝ (Space d), (∀ s, IsFiniteMeasure (τ s)) ∧
      (∀ᵐ s ∂dt, Spectrum (g s) (τ s)) ∧
      ∃ I : Ω → ℝ, Measurable I ∧ ξ.IsIntegral (lift S κ Z) I ∧ (∫ ω, I ω ∂P) = 0 ∧
        moment P 2 I = markMoment ξ.ν 2 * ∫⁻ s, twistedPower (S s) h (τ s) ∂dt ∧
        moment P 2 I ≤ markMoment ξ.ν 2 * ∫⁻ s, ENNReal.ofReal (g s 0) * spectralPower (S s) h ∂dt := by
  let _ := ξ.isProbability
  obtain ⟨σ,hs,hσ⟩ := a.spectralKernel hz.measurable
  have hτ : ∀ᵐ s ∂dt, IsFiniteMeasure (σ s) ∧ Spectrum (g s) (σ s) :=
    hσ.mono fun s h => ⟨hs s,h⟩
  have e := measureIntegralSpectral hw hz a b hτ hk hp hC hu he
  exact ⟨by rwa [spectral_total b hk hp],e.1,σ,hs,hσ,e.2⟩

end BJ2026
