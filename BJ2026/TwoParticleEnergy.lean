module

public import BJ2026.PairSlicing

/-!
# The two-particle identity in the proof of Theorem 7.7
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


theorem energy_bdd_scaled (A : A1 κ h f) (S : SymmetricStep (greenMeasure d) (greenJump h))
    (H : SpatialHomogeneity f a) (ha : a < 2) (hq : 0 < q) :
    BddAbove (energyValues (fun x => q*f x)) := by
  let t := q^(1/(2-a))
  have ht : 0 < t := by unfold t; positivity
  have hqt : q*t^a = t^2 := by
    apply (eq_div_iff (by positivity : t^a ≠ 0)).mp
    rw [← Real.rpow_two t,← Real.rpow_sub ht]
    unfold t
    rw [← Real.rpow_mul hq.le,div_mul_cancel₀ _ (sub_pos.mpr ha).ne',Real.rpow_one]
  obtain ⟨r,hr⟩ : BddAbove (energyValues f) := ⟨_,(variational_isLUB A S H ha).1⟩
  refine ⟨r*t^2,(dilation_upper A.c.kernel.1 H hq ht hqt).mpr ?_⟩
  rwa [mul_div_cancel_right₀ _ (by positivity)]

theorem twoParticle_relative (A : A1 κ h f) (S : SymmetricStep (greenMeasure d) (greenJump h))
    (H : SpatialHomogeneity f a) (ha : a < 2) (hq : 0 < q) :
    twoParticleEnergy (fun x => q * f x) =
      variationalEnergy (fun x => q * (Real.sqrt 2)^(-a) * f x) := by
  have hq' : 0 < q * (Real.sqrt 2)^(-a) := by positivity
  rw [twoParticleEnergy,relative_values H q]
  apply relativeEnergy_eq (measurable_const.mul A.c.kernel.1)
    (fun x => mul_nonneg hq'.le (A.pos x)) _ (energy_bdd_scaled A S H ha hq')
  intro k D U
  change Integrable (fun x => q * (Real.sqrt 2)^(-a) * f x * k x ^ 2) volume
  simp only [mul_assoc]
  exact ((U.potential_integrable A S).const_mul _).const_mul _

/-- Equation (scaling) for q times the covariance. The gradient cost
in the center coordinate disappears only after taking the supremum. -/
theorem twoParticleEnergy_scale (A : A1 κ h f) (S : SymmetricStep (greenMeasure d) (greenJump h))
    (H : SpatialHomogeneity f a) (ha : a < 2) (hq : 0 < q) :
    twoParticleEnergy (fun x => q * f x) =
      (2:ℝ)^(-a/(2-a)) * variationalEnergy (fun x => q*f x) := by
  have hq' : 0 < q * (Real.sqrt 2)^(-a) := by positivity
  rw [twoParticle_relative A S H ha hq,variationalEnergy_scale A S H ha hq',
    variationalEnergy_scale A S H ha hq,Real.mul_rpow hq.le (by positivity),
    ← Real.rpow_mul (by positivity),Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num),
    show (1:ℝ)/2 * (-a * (2/(2-a))) = -a/(2-a) by ring]
  ring

theorem twoParticleEnergy_eq (A : A1 κ h f) (S : SymmetricStep (greenMeasure d) (greenJump h))
    (H : SpatialHomogeneity f a) (ha : a < 2) :
    twoParticleEnergy f = (2:ℝ)^(-a/(2-a)) * variationalEnergy f := by
  simpa only [one_mul] using twoParticleEnergy_scale A S H ha zero_lt_one

end BJ2026
