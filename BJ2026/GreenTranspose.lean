module

public import BJ2026.ReflectedSymbol
public import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# Convolution on Schwartz tests and transposition to tempered distributions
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

/-- The function of y given by φ(x-y). -/
def translateReflect (x : Space d) (φ : 𝓢(Space d,ℂ)) : 𝓢(Space d,ℂ) :=
  𝓕⁻ (𝓕⁻ (shiftTest x φ))

theorem translateReflect_apply (x y : Space d) (φ : 𝓢(Space d,ℂ)) :
    translateReflect x φ y = φ (x-y) := by
  rw [translateReflect,schwartz_inverse_twice,shiftTest_apply,neg_add_eq_sub]

theorem translateReflect_inverse (x y : Space d) (φ : 𝓢(Space d,ℂ)) :
    𝓕⁻ (translateReflect x φ) y = phase y (-x) * 𝓕 φ y := by
  rw [translateReflect,schwartz_inverse_twice,inverse_shift,schwartz_inverse_neg,neg_neg,
    phase_symm y]
  simp [phase]

/-- Fourier transform of a Green distribution with a smooth multiplier. -/
def GreenSymbol (G : 𝓢'(Space d,ℂ)) (g : Space d → ℂ) :=
  ∃ hg : g.HasTemperateGrowth, 𝓕 G = hg.toTemperedDistribution volume

theorem GreenSymbol.on_test (H : GreenSymbol G g) (φ : 𝓢(Space d,ℂ)) :
    G φ = ∫ u, 𝓕⁻ φ u * g u := by
  obtain ⟨hg,he⟩ := H
  have h := congrArg (fun T : 𝓢'(Space d,ℂ) => T (𝓕⁻ φ)) he
  simpa only [TemperedDistribution.fourier_apply,fourier_fourierInv_eq,
    Function.HasTemperateGrowth.toTemperedDistribution_apply,smul_eq_mul] using h

theorem GreenSymbol.convolve_test (H : GreenSymbol G g) (φ : 𝓢(Space d,ℂ)) (x : Space d) :
    fourierMultiplierCLM ℂ g φ x = G (translateReflect x φ) := by
  have hg := H.choose
  rw [fourierMultiplierCLM_apply,schwartz_inverse_neg,fourier_coe,← massFT_volume,massFT,
    H.on_test]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [translateReflect_inverse,smulLeftCLM_apply_apply hg,smul_eq_mul]
  ring

/-- The reflected distribution acts on φ at x by evaluating G on y ↦ φ(x+y). -/
def reflectedAction (g : Space d → ℂ) : 𝓢(Space d,ℂ) →L[ℂ] 𝓢(Space d,ℂ) :=
  fourierCLM ℂ _ ∘L smulLeftCLM ℂ g ∘L fourierInvCLM ℂ _

theorem GreenSymbol.reflected (H : GreenSymbol G g) (φ : 𝓢(Space d,ℂ)) (x : Space d) :
    reflectedAction g φ x = G (shiftTest x φ) := by
  have hg := H.choose
  change 𝓕 (smulLeftCLM ℂ g (𝓕⁻ φ)) x = _
  rw [fourier_coe,← massFT_volume,massFT,H.on_test]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [inverse_shift,phase_symm x,smulLeftCLM_apply_apply hg,smul_eq_mul]
  ring

/-- Both convolution actions are characterized by pointwise pairing.
Transposition is therefore independent of the choice of multiplier. -/
def TransposedConvolution (G S T : 𝓢'(Space d,ℂ)) : Prop :=
  ∀ φ ψ : 𝓢(Space d,ℂ), (∀ x, ψ x = G (shiftTest x φ)) → T φ = S ψ

theorem GreenSymbol.transpose (H : GreenSymbol G g) (S : 𝓢'(Space d,ℂ)) :
    TransposedConvolution G S (TemperedDistribution.fourierMultiplierCLM ℂ g S) := by
  intro φ ψ he
  have e : reflectedAction g φ = ψ := by
    ext1 x
    rw [H.reflected,he]
  exact congrArg S e

theorem GreenSymbol.fourier_convolution (H : GreenSymbol G g) {T : 𝓢'(Space d,ℂ)}
    (hT : TransposedConvolution G S T) :
    𝓕 T = TemperedDistribution.smulLeftCLM ℂ g (𝓕 S) := by
  have e : T = TemperedDistribution.fourierMultiplierCLM ℂ g S := by
    ext1 φ
    exact hT φ (reflectedAction g φ) (H.reflected φ)
  rw [e,TemperedDistribution.fourierMultiplierCLM_apply,fourier_fourierInv_eq]

end BJ2026
