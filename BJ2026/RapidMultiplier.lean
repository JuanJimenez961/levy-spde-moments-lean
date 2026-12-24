module

public import BJ2026.SymbolBound

/-!
# Equivalence of rapid decrease and a smooth Fourier multiplier on Schwartz space
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {d : ℕ} {g h : Space d → ℂ} {κ : Space d → ℝ}
    {G S : 𝓢'(Space d,ℂ)} {φ ψ : 𝓢(Space d,ℂ)} {x y : Space d} {s t : ℝ}

open Metric
variable {A M : TestOperator d}

def RapidConvolver (G : 𝓢'(Space d,ℂ)) : Prop := ∃ A, ActsByConvolution G A

theorem GreenSymbol.rapid (H : GreenSymbol G g) : RapidConvolver G :=
  ⟨fourierMultiplierCLM ℂ g,H.convolve_test⟩

theorem translateReflect_twice (φ : 𝓢(Space d,ℂ)) :
    translateReflect 0 (translateReflect 0 φ) = φ := by
  ext1 x
  simp only [translateReflect_apply,zero_sub,neg_neg]

theorem ActsByConvolution.unique (hA : ActsByConvolution G A) (hB : ActsByConvolution S A) :
    G = S := by
  ext1 φ
  have h := (hA (translateReflect 0 φ) 0).symm.trans (hB (translateReflect 0 φ) 0)
  simpa only [translateReflect_twice] using h

theorem ActsByConvolution.green (hA : ActsByConvolution G A) :
    ∃ g, GreenSymbol G g ∧ A = fourierMultiplierCLM ℂ g := by
  obtain ⟨g,hg,hM⟩ := hA.multiplier
  let S := 𝓕⁻ (hg.toTemperedDistribution volume)
  have hs : GreenSymbol S g := ⟨hg,fourier_fourierInv_eq _⟩
  have he : A = fourierMultiplierCLM ℂ g := by
    ext1 φ
    apply (fourierEquiv ℂ _).injective
    change 𝓕 (A φ) = 𝓕 (fourierMultiplierCLM ℂ g φ)
    rw [fourierMultiplierCLM_apply,fourier_fourierInv_eq]
    ext1 x
    have ht := hM (𝓕 φ) x
    rw [symbolOperator_apply,fourierInv_fourier_eq] at ht
    rw [smulLeftCLM_apply_apply hg,smul_eq_mul,ht]
  have e : G = S := hA.unique (he.symm ▸ (show ActsByConvolution S
    (fourierMultiplierCLM ℂ g) from hs.convolve_test))
  exact ⟨g,e.symm ▸ hs,he⟩

theorem rapidConvolver_iff (G : 𝓢'(Space d,ℂ)) :
    RapidConvolver G ↔ ∃ g, GreenSymbol G g := by
  refine ⟨fun ⟨_,hA⟩ => ?_,fun ⟨_,hg⟩ => hg.rapid⟩
  obtain ⟨g,hg,_⟩ := hA.green
  exact ⟨g,hg⟩

theorem GreenSymbol.unique (H : GreenSymbol G g) (J : GreenSymbol G h) : g = h := by
  have hg := H.choose.1.continuous
  have hh := J.choose.1.continuous
  apply (hg.ae_eq_iff_eq volume hh).mp
  refine schwartz_unique hg.locallyIntegrable hh.locallyIntegrable fun φ => ?_
  simpa only [fourierInv_fourier_eq] using (H.on_test (𝓕 φ)).symm.trans (J.on_test (𝓕 φ))

theorem RapidConvolver.convolution (H : RapidConvolver G) (S : 𝓢'(Space d,ℂ)) :
    ∃! T, TransposedConvolution G S T := by
  obtain ⟨g,hg⟩ := (rapidConvolver_iff _).mp H
  refine ⟨_,hg.transpose S,fun T hT => ?_⟩
  ext1 φ
  exact hT φ (reflectedAction g φ) (hg.reflected φ)

end BJ2026
