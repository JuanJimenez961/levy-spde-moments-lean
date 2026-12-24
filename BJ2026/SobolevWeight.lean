module

public import BJ2026.HomogeneousColor
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The real Fourier characterization of H¹ and the two terms of the variational problem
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

/-- The inhomogeneous Sobolev weight for the exp(-2πi ⟪x,ξ⟫) convention. -/
def sobolevWeight (x : Space d) := ENNReal.ofReal (1 + angular x ^ 2)

theorem sobolevWeight_meas : Measurable (sobolevWeight (d := d)) :=
  (measurable_const.add (angular_continuous.measurable.pow_const 2)).ennreal_ofReal

theorem sobolevWeight_ge (x : Space d) : 1 ≤ sobolevWeight x := by
  rw [sobolevWeight, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))

theorem green_cancel (x : Space d) : greenWeight 1 x * sobolevWeight x = 1 :=
  ENNReal.inv_mul_cancel (one_pos.trans_le (sobolevWeight_ge x)).ne' ENNReal.ofReal_ne_top

def sobolevMeasure (d : ℕ) := (volume : Measure (Space d)).withDensity sobolevWeight

instance (d : ℕ) : IsLocallyFiniteMeasure (sobolevMeasure d) :=
  IsLocallyFiniteMeasure.withDensity_ofReal
    (continuous_const.add (angular_continuous.pow 2))

theorem le_sobolevMeasure (d : ℕ) : volume ≤ sobolevMeasure d := by
  refine Measure.le_iff.mpr (fun A hA => ?_)
  rw [sobolevMeasure,withDensity_apply _ hA]
  simpa only [setLIntegral_one] using
    (lintegral_mono (μ := (volume : Measure (Space d)).restrict A) sobolevWeight_ge)

theorem sobolev_integral (hf : Measurable F) :
    (∫⁻ x, F x ∂sobolevMeasure d) = ∫⁻ x, sobolevWeight x * F x :=
  lintegral_withDensity_eq_lintegral_mul volume sobolevWeight_meas hf

def sobolevEnergy (ψ : Space d → ℂ) := power2 (sobolevMeasure d) ψ

def kineticEnergy (ψ : Space d → ℂ) :=
  ∫⁻ x, ENNReal.ofReal (angular x ^ 2) * ‖ψ x‖ₑ ^ (2:ℝ)

def potentialEnergy (f : Space d → ℝ) (φ : Space d → ℂ) :=
  ∫⁻ x, ENNReal.ofReal (f x) * ‖φ x‖ₑ ^ (2:ℝ)

theorem sobolevEnergy_split (hm : Measurable ψ) :
    sobolevEnergy ψ = power2 volume ψ + kineticEnergy ψ := by
  rw [sobolevEnergy,power2,sobolev_integral (hm.eNorm.pow_const (2:ℝ))]
  simp only [sobolevWeight,ENNReal.ofReal_add zero_le_one (sq_nonneg _),ENNReal.ofReal_one,
    add_mul,one_mul,lintegral_add_left (hm.eNorm.pow_const (2:ℝ))]
  rfl

/-- A real H¹ representative and its distributional Fourier transform. -/
structure SobolevTest (k : Space d → ℝ) (ψ : Space d → ℂ) : Prop where
  physical : Measurable k
  freq : Measurable ψ
  transform : WeakTransform (complexify k) ψ
  finite : sobolevEnergy ψ ≠ ∞

theorem SobolevTest.mass (T : SobolevTest k ψ) :
    power2 volume (complexify k) = power2 volume ψ := T.transform.energy

theorem SobolevTest.freqLp (T : SobolevTest k ψ) :
    MemLp ψ 2 (sobolevMeasure d) := by
  have ht := T.finite
  rw [sobolevEnergy,power2_eq T.freq.aestronglyMeasurable,ENNReal.rpow_two] at ht
  exact lt_top_iff_ne_top.mpr fun e => ht (by rw [e]; simp)

theorem SobolevTest.physLp (T : SobolevTest k ψ) :
    MemLp (complexify k) 2 volume :=
  T.transform.memLp.mpr (T.freqLp.mono_measure (le_sobolevMeasure d))

end BJ2026
