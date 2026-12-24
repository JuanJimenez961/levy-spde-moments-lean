module

public import BJ2026.EnergyTruncation
public import BJ2026.KernelRepresentatives
public import BJ2026.GreenDecay

/-!
# Remark 8. Spatial form of the spectral integral, including infinite values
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

variable {Q : Space d → ℝ}

def spatialDalang (f : Space d → ℝ) :=
  ∫⁻ x, besselE d 2 x * ‖f x‖ₑ

theorem gammaWeight_one (a t : ℝ) : gammaWeight 1 a t = expo (-a) t := by
  simp [gammaWeight,timePower,Real.Gamma_one]

theorem bessel_two_formula (x : Space d) :
    besselE d 2 x = ∫⁻ t, expo (-1) t * ‖heat d (2*t) x‖ₑ ∂dt := by
  simp only [besselE,heatMix,mixture,show (2:ℝ)/2 = 1 by norm_num,gammaWeight_one]

theorem PositiveSpectrum.spatialDalang_eq (A : PositiveSpectrum f Q) :
    spatialDalang f = ∫⁻ u, greenWeight 1 u * ‖Q u‖ₑ := by
  have e := A.positive_energy (bessel_meas d 1) (bessel_integrable d zero_lt_one)
    (bessel_nonneg _)
  rw [kernelPair_density A.pair.kernel.1 (bessel_meas _ _)] at e
  have hb (x : Space d) : auto (bessel d 1) x = besselE d 2 x := by
    simpa only [show (2:ℝ)/2 = 1 by norm_num] using bessel_auto zero_lt_two x
  simp only [hb,zero_add] at e
  change spatialDalang f = power2 (testLaw Q) (measureFT (besselMeasure d)) at e
  rw [e,power2,testLaw,spatialLaw]
  simp_rw [green_bessel]
  rw [lintegral_withDensity_eq_lintegral_mul volume A.growth.1.eNorm (greenWeight_meas _)]
  exact lintegral_congr (fun _ => mul_comm _ _)

theorem A1.spatialDalang_eq (A : A1 κ h f) :
    spatialDalang f = ∫⁻ u, greenWeight 1 u * symbolDensity h u := by
  rw [A.covSpectrum.spatialDalang_eq]
  simp only [symbolDensity,ENNReal.rpow_two,← ofReal_norm,Real.norm_of_nonneg (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _)]

theorem A1.dalang_iff (A : A1 κ h f) :
    Dalang h ↔ spatialDalang f ≠ ∞ := by
  rw [A.spatialDalang_eq]
  exact ⟨fun hd => hd.finite,fun hi => ⟨A.a.symbol.1,hi⟩⟩

end BJ2026
