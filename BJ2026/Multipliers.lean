module

public import BJ2026.FrequencyBox
public import BJ2026.WaveLaplace

/-!
# Heat and wave Fourier multipliers in the unitary frequency variable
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

variable {ρ : Kernel ℝ (Space d)} {t s : ℝ}

variable {β : ℝ} {F : Space d → ℝ≥0∞} {c C : ℝ≥0∞}

def angular (u : Space d) := 2 * Real.pi * ‖u‖
theorem angular_continuous : Continuous (angular (d := d)) :=
  continuous_const.mul continuous_norm

def heatFactor (t w : ℝ) := Real.exp (-t*w^2/2)

def HeatSymbol (G : Kernel ℝ (Space d)) :=
  ∀ t, 0 < t → ∀ u, measureFT (G t) u = (heatFactor t (angular u) : ℂ)

def WaveSymbol (G : Kernel ℝ (Space d)) :=
  ∀ t, 0 < t → ∀ u, measureFT (G t) u = (waveFactor t (angular u) : ℂ)

def greenWeight (q : ℝ) (u : Space d) := (ENNReal.ofReal (q + angular u ^ 2))⁻¹

theorem greenWeight_meas (q : ℝ) : Measurable (greenWeight (d := d) q) :=
  (measurable_const.add (angular_continuous.measurable.pow_const 2)).ennreal_ofReal.inv

theorem heatFactor_sq (t w : ℝ) :
    ‖(heatFactor t w : ℂ)‖ₑ ^ (2:ℝ) = expo (-(w^2)) t := by
  rw [ENNReal.rpow_two,eNorm_complex_ofReal,heatFactor,
    Real.eNorm_of_nonneg (Real.exp_pos _).le,← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← Real.exp_nat_mul,expo]
  congr 2
  push_cast
  ring

theorem HeatSymbol.laplace (b : HeatSymbol G) (hb : 0 < β) (u : Space d) :
    resolvent G β u = greenWeight β u := by
  rw [greenWeight,← laplace_one (show 0 < β + angular u ^ 2 by positivity)]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ s ∂dt, 0 < s from ae_restrict_mem measurableSet_Ioi] with s hs
  simp only [b s hs,heatFactor_sq,← expo_add,neg_add]

theorem WaveSymbol.laplace (b : WaveSymbol G) (hb : 0 < β) (u : Space d) :
    resolvent G β u = (ENNReal.ofReal (2*β))⁻¹ * greenWeight (β^2/4) u := by
  have h₁ : 0 < 2*β := by positivity
  have h₂ : 0 < β^2/4+angular u^2 := by positivity
  have h := laplace_wave_en hb (angular u)
  rw [ENNReal.ofReal_mul (inv_pos.mpr h₁).le,ENNReal.ofReal_inv_of_pos h₁,
    ENNReal.ofReal_inv_of_pos h₂] at h
  rw [greenWeight,← h]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ s ∂dt, 0 < s from ae_restrict_mem measurableSet_Ioi] with s hs
  simp only [b s hs]

def upsilon (h : Space d → ℂ) (D : PositiveBox d) (q : ℝ) :=
  ∫⁻ u in D.region, greenWeight q u * symbolDensity h u

theorem HeatSymbol.box (b : HeatSymbol G) (h : Space d → ℂ) (D : PositiveBox d) (hb : 0 < β) :
    boxIntegral G h D β = upsilon h D β :=
  lintegral_congr fun u => congrArg (· * symbolDensity h u) (b.laplace hb u)

theorem WaveSymbol.box (b : WaveSymbol G) (h : Space d → ℂ) (D : PositiveBox d) (hb : 0 < β) :
    boxIntegral G h D β = (ENNReal.ofReal (2*β))⁻¹ * upsilon h D (β^2/4) := by
  unfold boxIntegral upsilon
  simp_rw [b.laplace hb,mul_assoc]
  exact lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)))

end BJ2026
