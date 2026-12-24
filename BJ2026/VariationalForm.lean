module

public import BJ2026.SobolevUnit

/-!
# The physical variational problem and the optimal resolvent bound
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

/-- Values in the real one-particle variational problem of Section 7. -/
def energyValues (f : Space d → ℝ) : Set ℝ :=
  {r | ∃ k ψ, SobolevUnit k ψ ∧ r = testPotential f k - dirichlet ψ / 2}

def variationalEnergy (f : Space d → ℝ) := sSup (energyValues f)

theorem energyValues_nonempty (f : Space d → ℝ) : (energyValues f).Nonempty := by
  obtain ⟨k,ψ,T⟩ := sobolevUnit_exists d
  exact ⟨_,k,ψ,T,rfl⟩

theorem upper_energy (f : Space d → ℝ) (r : ℝ) :
    r ∈ upperBounds (energyValues f) ↔
      ∀ k ψ, SobolevTest k ψ → testPotential f k ≤ r * testMass k + dirichlet ψ / 2 := by
  constructor
  · intro H k ψ T
    rcases eq_or_lt_of_le (show 0 ≤ testMass k from ENNReal.toReal_nonneg) with he|hp
    · have hd : 0 ≤ dirichlet ψ := ENNReal.toReal_nonneg
      rw [T.potential_zero he.symm,← he,mul_zero,zero_add]
      positivity
    obtain ⟨c,hc,U⟩ := T.normalize hp
    have h := H (show testPotential f (fun x => c * k x) -
        dirichlet (fun x => (c:ℂ)*ψ x) / 2 ∈ energyValues f from ⟨_,_,U,rfl⟩)
    have hu := U.unit
    rw [mass_mul] at hu
    rw [testPotential_mul,dirichlet_mul] at h
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp
    rw [mul_add,mul_left_comm (c^2) r,hu,mul_one]
    linarith
  · rintro H _ ⟨k,ψ,T,rfl⟩
    have h := H k ψ T.toSobolevTest
    rw [T.unit,mul_one] at h
    linarith

theorem energy_upper_nonneg (hb : r ∈ upperBounds (energyValues f)) : 0 ≤ r := by
  obtain ⟨k,ψ,T⟩ := sobolevUnit_exists d
  have h (t : ℝ) (ht : 0 < t) : -(t^2 * dirichlet ψ) / 2 ≤ r := by
    have he := hb (show testPotential f (rescaleR t k) -
      dirichlet (rescaleC t⁻¹ ψ)/2 ∈ energyValues f from ⟨_,_,T.rescale ht,rfl⟩)
    rw [T.kinetic_rescale ht] at he
    linarith [show 0 ≤ testPotential f (rescaleR t k) from ENNReal.toReal_nonneg]
  let t := fun n : ℕ => 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := (((ht.pow 2).mul_const (dirichlet ψ)).neg).div_const 2
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,neg_zero,zero_div] at hl
  exact le_of_tendsto hl (Eventually.of_forall fun n => h _ (by dsimp [t]; positivity))

theorem real_resolvent_iff (A : A1 κ h f) (S : SymmetricStep (greenMeasure d) (greenJump h))
    (hr : 0 ≤ r) :
    (rho h).toReal ≤ r ↔
      ∀ k ψ, SobolevTest k ψ → testPotential f k ≤ r * (testMass k + dirichlet ψ) := by
  have hi : rho h ≠ ∞ := S.rayleigh_finite
  rw [← ENNReal.le_ofReal_iff_toReal_le hi hr,← sobolev_bound_iff A S,SobolevBound]
  refine forall_congr' fun k => forall_congr' fun ψ => forall_congr' fun T => ?_
  rw [← ENNReal.toReal_le_toReal (T.potential_finite A S)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top T.finite),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr,T.total]
  rfl

theorem upper_energy_dilate (A : A1 κ h f) (S : SymmetricStep (greenMeasure d) (greenJump h))
    (H : SpatialHomogeneity f a) (ht : 0 < t) :
    t^2/2 ∈ upperBounds (energyValues f) ↔ (rho h).toReal ≤ (t^2/2) / t^a := by
  rw [upper_energy,real_resolvent_iff A S (by positivity)]
  constructor
  · intro h k ψ T
    have he := h _ _ (T.rescale ht)
    rw [T.potential_rescale ht A.c.kernel.1 H,T.mass_rescale ht,T.kinetic_rescale ht] at he
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < t^a)]
    linarith
  · intro h k ψ T
    have ht' := inv_pos.mpr ht
    have he := h _ _ (T.rescale ht')
    rw [T.potential_rescale ht' A.c.kernel.1 H,T.mass_rescale ht',T.kinetic_rescale ht',
      Real.inv_rpow ht.le,inv_pow] at he
    have hw := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ t^a)
    rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,← mul_assoc,
      mul_div_cancel₀ _ (by positivity : t^a ≠ 0),mul_add] at hw
    convert hw using 2
    field_simp

end BJ2026
