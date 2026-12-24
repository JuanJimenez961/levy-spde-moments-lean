module

public import BJ2026.SobolevDilation

/-!
# Normalization and nonemptiness of the real unit sphere in H¹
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

theorem energy_mul_const (m : Measure (Space d)) (c : ℝ) (φ : Space d → ℂ) :
    power2 m (fun x => (c:ℂ) * φ x) = ‖c‖ₑ^2 * power2 m φ := by
  rw [power2,power2,← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
  refine lintegral_congr fun x => ?_
  simp only [norm_mul,ENNReal.ofReal_mul (norm_nonneg _),ENNReal.rpow_two,mul_pow,
    ← ofReal_norm,Complex.norm_real]

theorem potential_mul_const (f : Space d → ℝ) (c : ℝ) (φ : Space d → ℂ) :
    potentialEnergy f (fun x => (c:ℂ) * φ x) = ‖c‖ₑ^2 * potentialEnergy f φ := by
  rw [potentialEnergy,potentialEnergy,← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
  refine lintegral_congr fun x => ?_
  simp only [norm_mul,ENNReal.ofReal_mul (norm_nonneg _),ENNReal.rpow_two,mul_pow,
    ← ofReal_norm,Complex.norm_real,mul_left_comm]

theorem complexify_mul (k : Space d → ℝ) (c : ℝ) :
    complexify (fun x => c * k x) = fun x => (c:ℂ) * complexify k x := by
  ext1
  simp only [complexify,Complex.ofReal_mul]

theorem SobolevTest.mul (T : SobolevTest k ψ) (c : ℝ) :
    SobolevTest (fun x => c*k x) (fun x => (c:ℂ)*ψ x) := by
  refine ⟨measurable_const.mul T.physical,measurable_const.mul T.freq,?_,?_⟩
  · rw [complexify_mul]
    exact T.transform.mul _
  · rw [sobolevEnergy,energy_mul_const]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) T.finite

theorem mass_mul (k : Space d → ℝ) (c : ℝ) :
    testMass (fun x => c*k x) = c^2 * testMass k := by
  rw [testMass,testMass,complexify_mul,energy_mul_const,ENNReal.toReal_mul,amplitude_real]

theorem testPotential_mul (f k : Space d → ℝ) (c : ℝ) :
    testPotential f (fun x => c*k x) = c^2 * testPotential f k := by
  rw [testPotential,testPotential,complexify_mul,potential_mul_const,ENNReal.toReal_mul,
    amplitude_real]

theorem dirichlet_mul (ψ : Space d → ℂ) (c : ℝ) :
    dirichlet (fun x => (c:ℂ)*ψ x) = c^2 * dirichlet ψ := by
  change (potentialEnergy (fun x => angular x ^ 2)
    (fun x => (c:ℂ)*ψ x)).toReal = _
  rw [potential_mul_const,ENNReal.toReal_mul,amplitude_real]
  rfl

theorem SobolevTest.mass_zero (T : SobolevTest k ψ) (h₀ : testMass k = 0) :
    k =ᵐ[volume] 0 := by
  rw [testMass,ENNReal.toReal_eq_zero_iff] at h₀
  have he := h₀.resolve_right T.mass_finite
  rwa [power2_complexify,moment_eq_zero_iff zero_lt_two T.physical.aemeasurable] at he

theorem SobolevTest.potential_zero (T : SobolevTest k ψ) (h₀ : testMass k = 0)
    (f : Space d → ℝ) : testPotential f k = 0 := by
  have he : potentialEnergy f (complexify k) = 0 := by
    rw [potentialEnergy,lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [T.mass_zero h₀] with x hx
    simp [complexify,hx]
  rw [testPotential,he,ENNReal.toReal_zero]

structure SobolevUnit (k : Space d → ℝ) (ψ : Space d → ℂ) : Prop extends SobolevTest k ψ where
  unit : testMass k = 1

theorem SobolevUnit.rescale (T : SobolevUnit k ψ) (ht : 0 < t) :
    SobolevUnit (rescaleR t k) (rescaleC t⁻¹ ψ) :=
  ⟨T.toSobolevTest.rescale ht,(T.mass_rescale ht).trans T.unit⟩

theorem SobolevTest.normalize (T : SobolevTest k ψ) (hp : 0 < testMass k) :
    ∃ c : ℝ, 0 < c ∧ SobolevUnit (fun x => c*k x) (fun x => (c:ℂ)*ψ x) := by
  refine ⟨(√(testMass k))⁻¹,by positivity,T.mul _,?_⟩
  rw [mass_mul,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem schwartz_kinetic (u : 𝓢(Space d,ℂ)) : kineticEnergy u ≠ ∞ := by
  have hi := ((schwartzSq u).integrable_pow_mul volume 2).const_mul ((2*π)^2)
  have he : (∫⁻ x, ‖(2*π)^2 * (‖x‖^2 * ‖schwartzSq u x‖)‖ₑ) = kineticEnergy u := by
    refine lintegral_congr fun x => ?_
    rw [schwartzSq_apply,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
      ← ofReal_norm,Real.norm_of_nonneg (by positivity),angular,mul_pow (2*π) ‖x‖,
      ← mul_assoc,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm,ENNReal.rpow_two]
  rw [← he]
  exact hi.hasFiniteIntegral.ne

theorem schwartz_sobolev (u : 𝓢(Space d,ℂ)) : sobolevEnergy u ≠ ∞ := by
  rw [sobolevEnergy_split u.continuous.measurable,ENNReal.add_ne_top]
  exact ⟨(power2_finite u.continuous.aestronglyMeasurable).mpr (u.memLp 2 volume),
    schwartz_kinetic u⟩

theorem sobolevUnit_exists (d : ℕ) :
    ∃ (k : Space d → ℝ) (ψ : Space d → ℂ), SobolevUnit k ψ := by
  obtain ⟨b,hb,hc,_,h₀⟩ := nonneg_cutoff (D := ({0} : Set (Space d))) (by simp)
  let u : 𝓢(Space d,ℂ) := postcompCLM Complex.ofRealCLM (hc.toSchwartzMap hb)
  have ht : SobolevTest b ⇑(𝓕 u : 𝓢(Space d,ℂ)) := by
    refine ⟨hb.continuous.measurable,(𝓕 u : 𝓢(Space d,ℂ)).continuous.measurable,?_,
      schwartz_sobolev _⟩
    rw [fourier_coe]
    exact ft_weak (u.integrable (μ := volume))
  have hp : 0 < testMass b := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun e => ?_
    have he := (Continuous.ae_eq_iff_eq volume hb.continuous continuous_zero).mp (ht.mass_zero e.symm)
    simpa [he] using h₀ 0 (by simp)
  obtain ⟨c,_,hu⟩ := ht.normalize hp
  exact ⟨_,_,hu⟩

end BJ2026
