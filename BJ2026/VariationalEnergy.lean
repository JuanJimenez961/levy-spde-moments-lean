module

public import BJ2026.VariationalForm

/-!
# Identification of the supremum in the homogeneous physical-space formula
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

def energyFactor (a R : ℝ) := (2*R)^(2/(2-a)) / 2

theorem energyFactor_nonneg (a : ℝ) (hR : 0 ≤ R) : 0 ≤ energyFactor a R := by
  unfold energyFactor
  positivity

theorem energyFactor_eq (ha : a < 2) (hR : 0 ≤ R) :
    energyFactor a R = (2:ℝ)^(a/(2-a))*R^(2/(2-a)) := by
  have hp : 0 < 2-a := sub_pos.mpr ha
  have he : 2/(2-a) = 1 + a/(2-a) := by field_simp; ring
  rw [energyFactor,Real.mul_rpow zero_le_two hR]
  conv_lhs =>
    lhs
    lhs
    rw [he,Real.rpow_add (by norm_num),Real.rpow_one]
  ring

theorem energyFactor_le (ha : a < 2) (hR : 0 ≤ R) (ht : 0 < t) :
    energyFactor a R ≤ t^2/2 ↔ R ≤ (t^2/2) / t^a := by
  have hp : 0 < 2-a := sub_pos.mpr ha
  have hz : 0 < 2/(2-a) := by positivity
  have he : t^2 = (t^(2-a))^(2/(2-a)) := by
    rw [← Real.rpow_mul ht.le,mul_div_cancel₀ _ hp.ne',Real.rpow_two]
  rw [energyFactor,div_le_div_iff_of_pos_right (by norm_num)]
  conv_lhs => rhs; rw [he]
  rw [Real.rpow_le_rpow_iff (by positivity) (by positivity) hz,
    Real.rpow_sub ht,Real.rpow_two,le_div_iff₀ (by positivity : 0 < t^a),
    le_div_iff₀ (by positivity : 0 < t^a)]
  constructor <;> intro h <;> linarith

theorem upper_energy_iff (A : A1 κ h f) (S : SymmetricStep (greenMeasure d) (greenJump h))
    (H : SpatialHomogeneity f a) (ha : a < 2) (hr : 0 < r) :
    r ∈ upperBounds (energyValues f) ↔ energyFactor a (rho h).toReal ≤ r := by
  have ht : 0 < √(2*r) := by positivity
  have he := (upper_energy_dilate A S H ht).trans
    (energyFactor_le ha ENNReal.toReal_nonneg ht).symm
  rwa [Real.sq_sqrt (by positivity),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he

theorem variational_isLUB (A : A1 κ h f) (S : SymmetricStep (greenMeasure d) (greenJump h))
    (H : SpatialHomogeneity f a) (ha : a < 2) :
    IsLUB (energyValues f) (energyFactor a (rho h).toReal) := by
  constructor
  · intro x hx
    apply le_of_forall_pos_le_add
    intro ε hε
    exact (upper_energy_iff A S H ha
      (add_pos_of_nonneg_of_pos (energyFactor_nonneg a ENNReal.toReal_nonneg) hε)).mpr
      (le_add_of_nonneg_right hε.le) hx
  · intro r hr
    apply le_of_forall_pos_le_add
    intro ε hε
    exact (upper_energy_iff A S H ha (add_pos_of_nonneg_of_pos (energy_upper_nonneg hr) hε)).mp
      (upperBounds_mono_mem (le_add_of_nonneg_right hε.le) hr)

theorem variationalEnergy_eq (A : A1 κ h f) (S : SymmetricStep (greenMeasure d) (greenJump h))
    (H : SpatialHomogeneity f a) (ha : a < 2) :
    variationalEnergy f = (2:ℝ)^(a/(2-a)) * (rho h).toReal^(2/(2-a)) :=
  ((variational_isLUB A S H ha).csSup_eq (energyValues_nonempty f)).trans
    (energyFactor_eq ha ENNReal.toReal_nonneg)

theorem variationalEnergy_nonneg (A : A1 κ h f)
    (S : SymmetricStep (greenMeasure d) (greenJump h))
    (H : SpatialHomogeneity f a) (ha : a < 2) : 0 ≤ variationalEnergy f := by
  rw [variationalEnergy_eq A S H ha]
  positivity

end BJ2026
