module

public import BJ2026.SignedHeatInput
public import BJ2026.DilationNorm
public import BJ2026.ConvolutionEstimate

/-!
# The unrestricted signed Schwartz inequality fails for every p above two
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {p q t r : ℝ} {φ ψ : 𝓢(Space d,ℂ)} {F : Space d → ℂ}

theorem signed_heat_spectral (ht : 0 < t) (hp : 0 < p) (A : 𝓢(Space d,ℂ)) :
    power2 (heatPowerSpectrum d t p) (𝓕 A : 𝓢(Space d,ℂ)) =
      heatPowerScale d t p * power2 volume (cConv volume A (complexify (heat d t))) := by
  have he := ((heat_spectral d ht).test A).energy
  have hm := (𝓕 A : 𝓢(Space d,ℂ)).continuous.measurable
  rw [he,power2,power2,heatPowerSpectrum,spatialLaw,
    lintegral_withDensity_eq_lintegral_mul _ (heatPowerDensity_meas d t p).ennreal_ofReal
      (hm.eNorm.pow_const (2:ℝ)),← lintegral_const_mul' _ _ (heatPowerScale_finite d ht hp)]
  refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply,heatPowerDensity,← heatH_sq,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (heatPowerScale_finite d ht hp),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ENNReal.rpow_two,eNorm_mul,mul_pow]
  ring

theorem power2_ae {G : Space d → ℂ} (he : F =ᵐ[volume] G) :
    power2 volume F = power2 volume G :=
  lintegral_congr_ae (he.mono fun x hx => by simp only [hx])

/-- All quantities are finite. The input is a real Schwartz function
and the heat color satisfies precisely the A3 spectral identity. -/
theorem signed_heat_counterexample (hd : 0 < d) (ht : 0 < t) (hp : 2 < p) :
    A3 (heat d t) p (heatPowerSpectrum d t p) ∧
      ∃ A : 𝓢(Space d,ℂ), (∀ x, conj (A x) = A x) ∧
        power2 (heatPowerSpectrum d t p) (𝓕 A : 𝓢(Space d,ℂ)) <
          lpSquare p (cConv volume A (complexify (heat d t))) ∧
        lpSquare p (cConv volume A (complexify (heat d t))) < ∞ := by
  have hp' : 0 < p := by linarith
  obtain ⟨φ,hφ,hr,hc⟩ := real_band_limited d
  obtain ⟨n,hn⟩ := (massDilation_exceeds hd hp hφ (heatPowerScale_finite d ht hp')).exists
  obtain ⟨A,hA,_,he⟩ := signed_heat_input ht hr hc n
  have he' : lpSquare p (cConv volume A (complexify (heat d t))) =
      lpSquare p (massDilation φ n) := by rw [lpSquare,lpSquare,eLpNorm_congr_ae he]
  refine ⟨heat_A3 d ht hp',A,hA,?_,?_⟩
  · rw [he',signed_heat_spectral ht hp',power2_ae he]
    exact hn
  rw [he']
  exact lt_top_iff_ne_top.mpr (lpSquare_finite _ _)

end BJ2026
