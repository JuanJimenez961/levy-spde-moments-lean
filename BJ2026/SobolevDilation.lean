module

public import BJ2026.SpectralApprox

/-!
# L²-normalized dilations and their action on the potential and Dirichlet integrals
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

def rescaleC (t : ℝ) (φ : Space d → ℂ) (x : Space d) :=
  (↑(t^((d:ℝ)/2) : ℝ) : ℂ) * φ (t • x)

def rescaleR (t : ℝ) (k : Space d → ℝ) (x : Space d) :=
  t^((d:ℝ)/2) * k (t • x)

theorem rescaleC_meas (t : ℝ) (hφ : Measurable φ) : Measurable (rescaleC t φ) :=
  measurable_const.mul (hφ.comp (measurable_id.const_smul t))

theorem rescale_complexify (t : ℝ) (k : Space d → ℝ) :
    complexify (rescaleR t k) = rescaleC t (complexify k) := by
  ext1
  simp only [complexify,rescaleR,rescaleC,Complex.ofReal_mul]

theorem rescaleC_norm (ht : 0 < t) (φ : Space d → ℂ) (x : Space d) :
    ‖rescaleC t φ x‖ₑ ^ (2:ℝ) = timePower d t * ‖φ (t • x)‖ₑ ^ (2:ℝ) := by
  rw [rescaleC,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ← ofReal_norm (↑(t^((d:ℝ)/2) : ℝ) : ℂ),Complex.norm_real,Real.norm_of_nonneg
    (by positivity),← ENNReal.ofReal_rpow_of_pos ht,← ENNReal.rpow_mul,div_mul_cancel₀
    (d:ℝ) (by norm_num)]
  rfl

theorem rescaleC_mass (ht : 0 < t) (hm : Measurable φ) :
    power2 volume (rescaleC t φ) = power2 volume φ := by
  rw [power2,power2,spatial_dilate (hm.eNorm.pow_const (2:ℝ)) ht]
  simp only [rescaleC_norm ht,lintegral_const_mul' _ _ (timePower_finite _ ht)]
  rfl

theorem rescaleC_potential (ht : 0 < t) (hf : Measurable f) (hm : Measurable φ)
    (H : SpatialHomogeneity f a) :
    potentialEnergy f (rescaleC t φ) = timePower a t * potentialEnergy f φ := by
  have h₀ : Measurable (fun x => ENNReal.ofReal (f x) * ‖φ x‖ₑ ^ (2:ℝ)) :=
    hf.ennreal_ofReal.mul (hm.eNorm.pow_const (2:ℝ))
  rw [potentialEnergy,potentialEnergy,spatial_dilate h₀ ht,mul_comm (timePower _ _),
    mul_assoc,← lintegral_mul_const' _ _ (timePower_finite _ ht),
    ← lintegral_const_mul' _ _ (show ENNReal.ofReal t ^ (d:ℝ) ≠ ∞ from timePower_finite d ht)]
  refine lintegral_congr_ae ?_
  filter_upwards [H t ht] with x hx
  have he : timePower a t * ENNReal.ofReal (f (t • x)) = ENNReal.ofReal (f x) := by
    rw [hx,ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_rpow_of_pos ht,
      show (ENNReal.ofReal t)^(-a)=timePower (-a) t from rfl,
      ← mul_assoc,timePower_mul _ (-a) ht,add_neg_cancel,timePower,ENNReal.rpow_zero,one_mul]
  rw [rescaleC_norm ht,← he]
  unfold timePower
  ring

theorem angular_homogeneous (d : ℕ) :
    SpatialHomogeneity (fun x : Space d => angular x ^ 2) (-2) := by
  intro t ht
  refine ae_of_all _ fun x => ?_
  simp only [angular,norm_smul,Real.norm_of_nonneg ht.le,neg_neg,Real.rpow_two]
  ring

theorem rescaleC_kinetic (ht : 0 < t) (hm : Measurable ψ) :
    kineticEnergy (rescaleC t⁻¹ ψ) = timePower 2 t * kineticEnergy ψ := by
  have he := rescaleC_potential (inv_pos.mpr ht) (angular_continuous.measurable.pow_const 2)
    hm (angular_homogeneous d)
  rw [timePower,ENNReal.ofReal_rpow_of_pos (inv_pos.mpr ht),Real.inv_rpow ht.le,
    ← Real.rpow_neg ht.le,neg_neg,← ENNReal.ofReal_rpow_of_pos ht] at he
  exact he

theorem WeakTransform.rescale (H : WeakTransform φ ψ) (ht : 0 < t) :
    WeakTransform (rescaleC t φ) (rescaleC t⁻¹ ψ) := by
  have he := (H.dilate ht).mul (↑(t^((d:ℝ)/2) : ℝ) : ℂ)
  refine he.congr EventuallyEq.rfl (ae_of_all _ fun x => ?_)
  dsimp only [rescaleC]
  rw [← mul_assoc,← Complex.ofReal_inv,← Complex.ofReal_mul,← Real.rpow_natCast,
    ← div_eq_mul_inv,← Real.rpow_sub ht,Real.inv_rpow ht.le,← Real.rpow_neg ht.le,
    show (d:ℝ)/2-d = -((d:ℝ)/2) by ring]

theorem SobolevTest.mass_finite (T : SobolevTest k ψ) :
    power2 volume (complexify k) ≠ ∞ :=
  (power2_finite T.physLp.aestronglyMeasurable).mpr T.physLp

theorem SobolevTest.kinetic_finite (T : SobolevTest k ψ) : kineticEnergy ψ ≠ ∞ := by
  have hi := T.finite
  rw [sobolevEnergy_split T.freq,ENNReal.add_ne_top] at hi
  exact hi.2

theorem SobolevTest.rescale (T : SobolevTest k ψ) (ht : 0 < t) :
    SobolevTest (rescaleR t k) (rescaleC t⁻¹ ψ) := by
  have hm := rescaleC_meas t⁻¹ T.freq
  refine ⟨measurable_const.mul (T.physical.comp (measurable_id.const_smul t)),hm,?_,?_⟩
  · rw [rescale_complexify]
    exact T.transform.rescale ht
  · rw [sobolevEnergy_split hm,rescaleC_mass (inv_pos.mpr ht) T.freq,
      rescaleC_kinetic ht T.freq,← T.mass,ENNReal.add_ne_top]
    exact ⟨T.mass_finite,ENNReal.mul_ne_top (timePower_finite _ ht) T.kinetic_finite⟩

def testMass (k : Space d → ℝ) := (power2 volume (complexify k)).toReal

def testPotential (f k : Space d → ℝ) := (potentialEnergy f (complexify k)).toReal

def dirichlet (ψ : Space d → ℂ) := (kineticEnergy ψ).toReal

theorem SobolevTest.total (T : SobolevTest k ψ) :
    (sobolevEnergy ψ).toReal = testMass k + dirichlet ψ := by
  rw [sobolevEnergy_split T.freq,← T.mass,ENNReal.toReal_add T.mass_finite T.kinetic_finite]
  rfl

theorem SobolevTest.mass_rescale (T : SobolevTest k ψ) (ht : 0 < t) :
    testMass (rescaleR t k) = testMass k := by
  rw [testMass,testMass,rescale_complexify,rescaleC_mass ht
    (show Measurable (complexify k) from Complex.continuous_ofReal.measurable.comp T.physical)]

theorem SobolevTest.potential_rescale (T : SobolevTest k ψ) (ht : 0 < t)
    (hf : Measurable f) (H : SpatialHomogeneity f a) :
    testPotential f (rescaleR t k) = t^a * testPotential f k := by
  rw [testPotential,testPotential,rescale_complexify,rescaleC_potential ht hf
    (show Measurable (complexify k) from Complex.continuous_ofReal.measurable.comp T.physical) H,ENNReal.toReal_mul,timePower,
    ENNReal.ofReal_rpow_of_pos ht,ENNReal.toReal_ofReal (by positivity)]

theorem SobolevTest.kinetic_rescale (T : SobolevTest k ψ) (ht : 0 < t) :
    dirichlet (rescaleC t⁻¹ ψ) = t ^ 2 * dirichlet ψ := by
  rw [dirichlet,dirichlet,rescaleC_kinetic ht T.freq,ENNReal.toReal_mul,timePower,
    ENNReal.ofReal_rpow_of_pos ht,Real.rpow_two,ENNReal.toReal_ofReal (sq_nonneg _)]

end BJ2026
