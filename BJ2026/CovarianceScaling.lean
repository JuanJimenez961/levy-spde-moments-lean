module

public import BJ2026.PhysicalEnergy

/-!
# Scaling the spatial covariance by a positive constant in the variational problem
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

theorem testPotential_covariance (hq : 0 ≤ q) (f k : Space d → ℝ) :
    testPotential (fun x => q*f x) k = q * testPotential f k := by
  have he : potentialEnergy (fun x => q*f x) (complexify k) =
      ENNReal.ofReal q * potentialEnergy f (complexify k) := by
    rw [potentialEnergy,potentialEnergy,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [ENNReal.ofReal_mul hq,mul_assoc]
  rw [testPotential,testPotential,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal hq]

theorem dilation_score (hf : Measurable f) (H : SpatialHomogeneity f a)
    (hq : 0 < q) (ht : 0 < t) (hqt : q*t^a = t^2) (T : SobolevUnit k ψ) :
    testPotential (fun x => q*f x) (rescaleR t k) - dirichlet (rescaleC t⁻¹ ψ) / 2 =
      t^2 * (testPotential f k - dirichlet ψ / 2) := by
  rw [testPotential_covariance hq.le,T.potential_rescale ht hf H,T.kinetic_rescale ht,
    ← mul_assoc,hqt]
  ring

theorem dilation_upper (hf : Measurable f) (H : SpatialHomogeneity f a)
    (hq : 0 < q) (ht : 0 < t) (hqt : q*t^a = t^2) :
    r ∈ upperBounds (energyValues (fun x => q*f x)) ↔
      r / t^2 ∈ upperBounds (energyValues f) := by
  constructor
  · rintro hu _ ⟨k,ψ,T,rfl⟩
    rw [le_div_iff₀ (by positivity : 0 < t^2),mul_comm,← dilation_score hf H hq ht hqt T]
    exact hu ⟨_,_,T.rescale ht,rfl⟩
  · rintro hu _ ⟨k,ψ,T,rfl⟩
    have ht' := inv_pos.mpr ht
    have he := hu (show testPotential f (rescaleR t⁻¹ k) -
      dirichlet (rescaleC (t⁻¹)⁻¹ ψ)/2 ∈ energyValues f from ⟨_,_,T.rescale ht',rfl⟩)
    rw [T.potential_rescale ht' hf H,T.kinetic_rescale ht',Real.inv_rpow ht.le,
      inv_pow,le_div_iff₀ (by positivity : 0 < t^2)] at he
    rw [testPotential_covariance hq.le]
    convert he using 1
    rw [sub_mul,mul_comm ((t^a)⁻¹ * _),← mul_assoc,show t^2*(t^a)⁻¹ = q by
      rw [← hqt,mul_inv_cancel_right₀ (by positivity)]]
    field_simp

theorem dilation_energy (hf : Measurable f) (H : SpatialHomogeneity f a)
    (hq : 0 < q) (ht : 0 < t) (hqt : q*t^a = t^2)
    (hb : BddAbove (energyValues f)) :
    variationalEnergy (fun x => q*f x) = t^2 * variationalEnergy f := by
  have he : IsLUB (energyValues f) (variationalEnergy f) :=
    isLUB_csSup (energyValues_nonempty f) hb
  refine IsLUB.csSup_eq ?_ (energyValues_nonempty _)
  constructor
  · rw [dilation_upper hf H hq ht hqt,mul_div_cancel_left₀ _ (by positivity)]
    exact he.1
  · intro r hr
    rw [mul_comm,← le_div_iff₀ (by positivity : 0 < t^2)]
    exact he.2 ((dilation_upper hf H hq ht hqt).mp hr)

/-- The scalar multiplying f is the square of the Gaussian noise amplitude. -/
theorem variationalEnergy_scale (A : A1 κ h f) (S : SymmetricStep (greenMeasure d) (greenJump h))
    (H : SpatialHomogeneity f a) (ha : a < 2) (hq : 0 < q) :
    variationalEnergy (fun x => q*f x) = q^(2/(2-a)) * variationalEnergy f := by
  have hd : 0 < 2-a := by linarith
  let t := q^(1/(2-a))
  have ht : 0 < t := by unfold t; positivity
  have hqt : q*t^a = t^2 := by
    apply (eq_div_iff (by positivity : t^a ≠ 0)).mp
    rw [← Real.rpow_two t,← Real.rpow_sub ht]
    unfold t
    rw [← Real.rpow_mul hq.le,div_mul_cancel₀ _ hd.ne',Real.rpow_one]
  rw [dilation_energy A.c.kernel.1 H hq ht hqt ⟨_,(variational_isLUB A S H ha).1⟩]
  unfold t
  rw [← Real.rpow_mul_natCast hq.le,show 1/(2-a)*↑(2:ℕ) = 2/(2-a) by push_cast; ring]

end BJ2026
