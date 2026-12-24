module

public import BJ2026.VariationalEnergy

/-!
# The physical-space exponent for a homogeneous covariance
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

def Dynamics.variationalRate (a q E : ℝ) : Dynamics → ℝ
  | .heat => q^(2/(2-a)) * (2:ℝ)^(-a/(2-a)) * E
  | .wave => q^(1/(3-a)) * (2:ℝ)^((2-3*a)/(6-2*a)) * E^((2-a)/(6-2*a))

def Dynamics.gaussianRate (a θ E : ℝ) : Dynamics → ℝ
  | .heat => θ^(4/(2-a)) * (2:ℝ)^(-a/(2-a)) * E
  | .wave => θ^(2/(3-a)) * (2:ℝ)^((2-3*a)/(6-2*a)) * E^((2-a)/(6-2*a))

/-- The paper states a limit for heat and an upper limit for the wave equation. -/
def Dynamics.rateStatement (F : ℝ → ℝ≥0∞) (r : ℝ) : Dynamics → Prop
  | .heat => Tendsto (scaledLog F) atTop (𝓝 (r : EReal))
  | .wave => growthRate F = (r : EReal)

theorem Dynamics.rate_of_limit (L : Dynamics) {F : ℝ → ℝ≥0∞}
    (ht : Tendsto (scaledLog F) atTop (𝓝 (r : EReal))) : L.rateStatement F r := by
  cases L with
  | heat => exact ht
  | wave => exact ht.limsup_eq

theorem Dynamics.gaussianRate_eq (L : Dynamics) {θ : ℝ} (hp : 0 ≤ θ) (a E : ℝ) :
    L.gaussianRate a θ E = L.variationalRate a (θ^2) E := by
  cases L <;> rw [gaussianRate,variationalRate,← Real.rpow_natCast_mul hp]
  · rw [show (↑(2:ℕ):ℝ) * (2/(2-a)) = 4/(2-a) by push_cast; ring]
  · rw [show (↑(2:ℕ):ℝ) * (1/(3-a)) = 2/(3-a) by push_cast; ring]

theorem heat_variational (hq : 0 ≤ q) (hR : 0 ≤ R) (a : ℝ) :
    Dynamics.heat.variationalRate a q ((2:ℝ)^(a/(2-a))*R^(2/(2-a))) =
      Dynamics.heat.spectralRate a q R := by
  rw [Dynamics.variationalRate,Dynamics.spectralRate,Real.mul_rpow hq hR,
    mul_assoc,← mul_assoc ((2:ℝ)^(-a/(2-a))),← Real.rpow_add (by norm_num),
    neg_div,neg_add_cancel,Real.rpow_zero,one_mul]

theorem wave_variational (hq : 0 ≤ q) (hR : 0 ≤ R) (ha : a < 2) :
    Dynamics.wave.variationalRate a q ((2:ℝ)^(a/(2-a))*R^(2/(2-a))) =
      Dynamics.wave.spectralRate a q R := by
  have h₂ : 0 < 2-a := by linarith
  have h₃ : 0 < 3-a := by linarith
  have h₆ : 0 < 6-2*a := by linarith
  have he : (2-3*a)/(6-2*a) + a/(2-a)*((2-a)/(6-2*a)) = (1-a)*(1/(3-a)) := by
    field_simp
    ring
  have hr : 2/(2-a)*((2-a)/(6-2*a)) = 1/(3-a) := by field_simp; ring
  rw [Dynamics.variationalRate,Dynamics.spectralRate,
    Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^(a/(2-a))) (by positivity),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_mul hR,hr,mul_assoc,
    ← mul_assoc ((2:ℝ)^((2-3*a)/(6-2*a))),← Real.rpow_add (by norm_num),he,
    Real.mul_rpow (by positivity) hR,Real.mul_rpow (by positivity) hq,
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem Dynamics.variationalRate_eq (L : Dynamics) (A : A1 κ h f)
    (S : SymmetricStep (greenMeasure d) (greenJump h))
    (H : SpatialHomogeneity f a) (ha : a < 2) (hq : 0 ≤ q) :
    L.variationalRate a q (variationalEnergy f) = L.spectralRate a q (rho h).toReal := by
  rw [variationalEnergy_eq A S H ha]
  cases L with
  | heat => exact heat_variational hq ENNReal.toReal_nonneg _
  | wave => exact wave_variational hq ENNReal.toReal_nonneg ha

end BJ2026
