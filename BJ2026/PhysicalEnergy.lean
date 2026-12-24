module

public import BJ2026.WeakGradient

/-!
# The exact one-particle formula with real weak gradients and Lebesgue integrals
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

open LineDeriv
variable {D : Fin d → Space d → ℝ} {i : Fin d}

theorem testMass_eq (hk : Measurable k) :
    testMass k = ∫ x, (k x)^2 := by
  rw [testMass,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (hk.pow_const (2:ℕ)).aestronglyMeasurable]
  simp only [power2,complexify,ofReal_sq,← ofReal_norm,Complex.norm_real,ENNReal.rpow_two]

theorem potentialEnergy_eq (hf : ∀ x, 0 ≤ f x) :
    potentialEnergy f (complexify k) = ∫⁻ x, ENNReal.ofReal (f x * k x ^ 2) := by
  simp only [potentialEnergy,ENNReal.ofReal_mul (hf _),ofReal_sq,complexify,← ofReal_norm,
    Complex.norm_real,ENNReal.rpow_two]

theorem testPotential_eq (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (hk : Measurable k) :
    testPotential f k = ∫ x, f x * k x ^ 2 := by
  rw [testPotential,potentialEnergy_eq hn,integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => mul_nonneg (hn _) (sq_nonneg _))
    (hf.mul (hk.pow_const (2:ℕ))).aestronglyMeasurable]

theorem RealH1.potential_integrable (T : RealH1 k D) (A : A1 κ h f)
    (S : SymmetricStep (greenMeasure d) (greenJump h)) :
    Integrable (fun x => f x * k x ^ 2) volume := by
  obtain ⟨ψ,U⟩ := T.sobolev
  refine ⟨(A.c.kernel.1.mul (T.meas.pow_const (2:ℕ))).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ =>
      mul_nonneg (A.pos _) (sq_nonneg _))).mpr ?_⟩
  rw [← potentialEnergy_eq A.pos]
  exact lt_top_iff_ne_top.mpr (U.potential_finite A S)

theorem RealH1.dirichlet_eq (T : RealH1 k D) (U : SobolevTest k ψ) :
    dirichlet ψ = ∫ x, ∑ i, (D i x)^2 := by
  have he (i) : power2 volume (partialSymbol i ψ) = power2 volume (complexify (D i)) :=
    ((U.transform.partial_iff (complexify_lp.mpr (T.grad i)) i).mp (T.weak i)).energy.symm
  have hi (i) : power2 volume (complexify (D i)) ≠ ∞ :=
    (power2_finite (complexify_lp.mpr (T.grad i)).aestronglyMeasurable).mpr
      (complexify_lp.mpr (T.grad i))
  rw [dirichlet,kinetic_sum U.freq,integral_finsetSum _ (f := fun i x => D i x ^ 2)
    (fun i _ => (T.grad i).integrable_sq)]
  simp only [he]
  rw [ENNReal.toReal_sum (fun i _ => hi i)]
  exact Finset.sum_congr rfl (fun i _ => testMass_eq (T.coord i))

def physicalValues (f : Space d → ℝ) : Set ℝ :=
  {r | ∃ k D, RealH1 k D ∧ (∫ x, k x ^ 2) = 1 ∧
    r = (∫ x, f x * k x ^ 2) - (∫ x, ∑ i, (D i x)^2) / 2}

theorem physicalValues_eq (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) :
    physicalValues f = energyValues f := by
  ext r
  constructor
  · rintro ⟨k,D,T,hu,rfl⟩
    obtain ⟨ψ,U⟩ := T.sobolev
    exact ⟨k,ψ,⟨U,(testMass_eq T.meas).trans hu⟩,by
      rw [testPotential_eq hf hn T.meas,T.dirichlet_eq U]⟩
  · rintro ⟨k,ψ,T,rfl⟩
    obtain ⟨D,U⟩ := T.realH1
    exact ⟨k,D,U,(testMass_eq T.physical).symm.trans T.unit,by
      rw [testPotential_eq hf hn T.physical,U.dirichlet_eq T.toSobolevTest]⟩

theorem variationalEnergy_physical (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) :
    variationalEnergy f = sSup {r | ∃ k D, RealH1 k D ∧ (∫ x, k x ^ 2) = 1 ∧
      r = (∫ x, f x * k x ^ 2) - (∫ x, ∑ i, (D i x)^2) / 2} :=
  congrArg sSup (physicalValues_eq hf hn).symm

end BJ2026
