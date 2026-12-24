module

public import BJ2026.SobolevApprox

/-!
# Reduction of the complex variational problem to two real tests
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

def realPartTest (u : 𝓢(Space d,ℂ)) : 𝓢(Space d,ℂ) :=
  postcompCLM (Complex.ofRealCLM.comp Complex.reCLM) u

def imagPartTest (u : 𝓢(Space d,ℂ)) : 𝓢(Space d,ℂ) :=
  postcompCLM (Complex.ofRealCLM.comp Complex.imCLM) u

theorem test_add_parts (u : 𝓢(Space d,ℂ)) :
    realPartTest u + Complex.I • imagPartTest u = u := by
  ext1 x
  change (↑(u x).re : ℂ) + Complex.I * (↑(u x).im : ℂ) = u x
  rw [mul_comm,Complex.re_add_im]

theorem test_sub_parts (u : 𝓢(Space d,ℂ)) (x : Space d) :
    (realPartTest u - Complex.I • imagPartTest u) x = conj (u x) := by
  change (↑(u x).re : ℂ) - Complex.I * (↑(u x).im : ℂ) = conj (u x)
  apply Complex.ext <;> simp

theorem fourier_part_sub (u : 𝓢(Space d,ℂ)) (x : Space d) :
    𝓕 (realPartTest u) x - Complex.I * 𝓕 (imagPartTest u) x = conj (𝓕 u (-x)) := by
  change (𝓕 (realPartTest u) - Complex.I • 𝓕 (imagPartTest u)) x = _
  rw [← fourier_smul,← fourier_sub,fourier_coe,fourier_coe,
    Real.fourier_eq,Real.fourier_eq,← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [test_sub_parts,Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul,map_mul]
  change phase y x * conj (u y) = conj (phase y (-x)) * conj (u y)
  rw [phase_symm y (-x),phase_neg,phase_symm x y,starRingEnd_self_apply]

theorem fourier_parts (u : 𝓢(Space d,ℂ)) (x : Space d) :
    ‖𝓕 u x‖ₑ ^ (2:ℝ) + ‖𝓕 u (-x)‖ₑ ^ (2:ℝ) =
      (2:ℝ≥0∞) * (‖𝓕 (realPartTest u) x‖ₑ ^ (2:ℝ) + ‖𝓕 (imagPartTest u) x‖ₑ ^ (2:ℝ)) := by
  have h := parallelogram_law_with_norm ℂ (𝓕 (realPartTest u) x)
    (Complex.I * 𝓕 (imagPartTest u) x)
  have he : 𝓕 (realPartTest u) x + Complex.I * 𝓕 (imagPartTest u) x = 𝓕 u x := by
    change (𝓕 (realPartTest u) + Complex.I • 𝓕 (imagPartTest u)) x = _
    rw [← fourier_smul,← FourierAdd.fourier_add,test_add_parts]
  rw [he,fourier_part_sub,RCLike.norm_conj,norm_mul,Complex.norm_I,one_mul] at h
  simpa only [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ENNReal.rpow_two]
    using congrArg ENNReal.ofReal h

theorem sobolev_neg (hm : Measurable ψ) :
    (∫⁻ x, ‖ψ (-x)‖ₑ ^ (2:ℝ) ∂sobolevMeasure d) = sobolevEnergy ψ := by
  rw [sobolevEnergy,power2,sobolev_integral (F := fun x => ‖ψ (-x)‖ₑ ^ (2:ℝ))
    ((hm.comp measurable_neg).eNorm.pow_const (2:ℝ)),sobolev_integral (hm.eNorm.pow_const (2:ℝ)),
    ← lintegral_neg_eq_self (fun x => sobolevWeight x * ‖ψ x‖ₑ ^ (2:ℝ))]
  simp only [sobolevWeight,angular,norm_neg]

theorem sobolev_parts (u : 𝓢(Space d,ℂ)) :
    sobolevEnergy ⇑(𝓕 u : 𝓢(Space d,ℂ)) =
      sobolevEnergy ⇑(𝓕 (realPartTest u) : 𝓢(Space d,ℂ)) +
      sobolevEnergy ⇑(𝓕 (imagPartTest u) : 𝓢(Space d,ℂ)) := by
  have hm (v : 𝓢(Space d,ℂ)) := (𝓕 v : 𝓢(Space d,ℂ)).continuous.measurable
  have he := lintegral_congr (μ := sobolevMeasure d) (fourier_parts u)
  rw [lintegral_add_left ((hm u).eNorm.pow_const (2:ℝ)),sobolev_neg (hm u),
    lintegral_const_mul' _ _ (by simp),lintegral_add_left ((hm (realPartTest u)).eNorm.pow_const (2:ℝ))] at he
  apply ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp) |>.mp
  rw [two_mul]
  exact he

theorem potential_parts (hf : Measurable f) (u : 𝓢(Space d,ℂ)) :
    potentialEnergy f u =
      potentialEnergy f (realPartTest u) + potentialEnergy f (imagPartTest u) := by
  have hm : Measurable (fun x => ENNReal.ofReal (f x) * ‖realPartTest u x‖ₑ ^ (2:ℝ)) :=
    hf.ennreal_ofReal.mul ((realPartTest u).continuous.measurable.eNorm.pow_const (2:ℝ))
  unfold potentialEnergy
  rw [← lintegral_add_left hm]
  refine lintegral_congr fun x => ?_
  rw [← mul_add]
  congr 1
  change ‖u x‖ₑ ^ (2:ℝ) =
    ‖(↑(u x).re : ℂ)‖ₑ ^ (2:ℝ) + ‖(↑(u x).im : ℂ)‖ₑ ^ (2:ℝ)
  simp only [ENNReal.rpow_two,← ofReal_norm,Complex.norm_real,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),Complex.sq_norm,Complex.normSq_apply,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,sq,sq]

def SobolevBound (f : Space d → ℝ) (C : ℝ≥0∞) :=
  ∀ k ψ, SobolevTest k ψ → potentialEnergy f (complexify k) ≤ C * sobolevEnergy ψ

theorem SobolevBound.real_test (H : SobolevBound f C) (u : 𝓢(Space d,ℂ))
    (hk : Measurable k) (he : complexify k = ⇑u)
    (hi : sobolevEnergy ⇑(𝓕 u : 𝓢(Space d,ℂ)) ≠ ∞) :
    potentialEnergy f u ≤ C * sobolevEnergy ⇑(𝓕 u : 𝓢(Space d,ℂ)) := by
  have ht : WeakTransform (complexify k) ⇑(𝓕 u : 𝓢(Space d,ℂ)) := by
    rw [he,fourier_coe]
    exact ft_weak u.integrable
  rw [← he]
  exact H k _ ⟨hk,(𝓕 u : 𝓢(Space d,ℂ)).continuous.measurable,ht,hi⟩

theorem SobolevBound.schwartz (H : SobolevBound f C) (hf : Measurable f)
    (u : 𝓢(Space d,ℂ)) (hi : sobolevEnergy ⇑(𝓕 u : 𝓢(Space d,ℂ)) ≠ ∞) :
    potentialEnergy f u ≤ C * sobolevEnergy ⇑(𝓕 u : 𝓢(Space d,ℂ)) := by
  rw [sobolev_parts,ENNReal.add_ne_top] at hi
  rw [potential_parts hf,sobolev_parts,mul_add]
  exact add_le_add
    (H.real_test _ (Complex.continuous_re.comp u.continuous).measurable rfl hi.1)
    (H.real_test _ (Complex.continuous_im.comp u.continuous).measurable rfl hi.2)

theorem SobolevBound.positive (H : SobolevBound f C) (A : A1 κ h f)
    (u : 𝓢(Space d,ℂ)) (hu : ∀ x, onPositiveAxis (u x)) (hi : sobolevEnergy u ≠ ∞) :
    spectralForm h (fun x => ‖u x‖ₑ) ≤ C * sobolevEnergy u := by
  rw [← potential_schwartz_eq A u hu]
  have he := H.schwartz A.c.kernel.1 (𝓕⁻ u)
  rw [fourier_fourierInv_eq] at he
  exact he hi

end BJ2026
