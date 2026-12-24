module

public import BJ2026.Twisted

/-!
# Fourier inversion for the autocorrelation of an L¹ ∩ L² function
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


variable {u v f g : Space d → ℂ}

theorem ft_continuous (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem ft_weak (hf : Integrable f) : WeakTransform f (𝓕 f) := by
  refine ⟨hf.locallyIntegrable,(ft_continuous hf).locallyIntegrable,fun φ => ?_⟩
  have he : (innerₗ (Space d)).flip = innerₗ (Space d) := by
    ext x y
    change ⟪y,x⟫ = ⟪x,y⟫
    rw [real_inner_comm]
  have e := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space d))
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ (φ.integrable (μ := volume)) hf
  rw [he] at e
  rw [fourier_coe]
  exact e

theorem ft_translate (f : Space d → ℂ) (x ξ : Space d) :
    𝓕 (fun w => f (w-x)) ξ = phase x ξ * 𝓕 f ξ := by
  have e := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ (Space d)) f (-x)) ξ
  rw [Circle.smul_def,smul_eq_mul] at e
  simp only [LinearMap.map_neg,LinearMap.neg_apply] at e
  simp only [sub_eq_add_neg]
  exact e

theorem inner_complex_toLp (hu : MemLp u 2) (hv : MemLp v 2) :
    inner ℂ (hu.toLp u) (hv.toLp v) = ∫ x, v x * conj (u x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
  simp only [hx,hy,RCLike.inner_apply]

theorem WeakTransform.inner (a : WeakTransform u f) (b : WeakTransform v g)
    (hu : MemLp u 2) (hv : MemLp v 2) :
    (∫ x, v x * conj (u x)) = ∫ ξ, g ξ * conj (f ξ) := by
  have hf := a.memLp.mp hu
  have hg := b.memLp.mp hv
  rw [← inner_complex_toLp hu hv,← inner_complex_toLp hf hg,
    ← a.plancherel hu hf,← b.plancherel hv hg,Lp.inner_fourier_eq]

theorem correlation_formula (h₁ : Integrable f) (h₂ : MemLp f 2) (r : Space d) :
    (∫ ξ, phase r ξ * ((‖𝓕 f ξ‖^2 : ℝ) : ℂ)) = ∫ x, f (x-r) * conj (f x) := by
  have e := (ft_weak h₁).inner (ft_weak (h₁.comp_sub_right r)) h₂
    (h₂.comp_measurePreserving (measurePreserving_sub_right volume r))
  rw [e]
  simp only [ft_translate,mul_assoc,Complex.mul_conj',Complex.ofReal_pow]

end BJ2026
