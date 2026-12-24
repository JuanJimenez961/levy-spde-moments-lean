module

public import BJ2026.SchwartzApprox

/-!
# A Schwartz convolver commutes with convolution by every Schwartz test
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
abbrev TestOperator (d : ℕ) := 𝓢(Space d,ℂ) →L[ℂ] 𝓢(Space d,ℂ)
variable {A M : TestOperator d}

def ActsByConvolution (G : 𝓢'(Space d,ℂ)) (A : TestOperator d) : Prop :=
  ∀ φ x, A φ x = G (translateReflect x φ)

theorem ActsByConvolution.shift (hA : ActsByConvolution G A) (φ : 𝓢(Space d,ℂ)) (y : Space d) :
    A (compSubConstCLM ℂ y φ) = compSubConstCLM ℂ y (A φ) := by
  ext1 x
  rw [compSubConstCLM_apply,hA,hA]
  apply congrArg G
  ext1 z
  rw [translateReflect_apply,compSubConstCLM_apply,translateReflect_apply,
    show x-z-y = x-y-z by abel]

theorem ActsByConvolution.grid (hA : ActsByConvolution G A) (q : SimpleFunc (Space d) (Space d))
    (φ ψ : 𝓢(Space d,ℂ)) : A (gridAvg q φ ψ) = gridAvg q φ (A ψ) := by
  simp only [gridAvg,map_sum,map_smul,hA.shift]

theorem ActsByConvolution.average_compact (hA : ActsByConvolution G A) (hc : HasCompactSupport (⇑φ))
    (ψ : 𝓢(Space d,ℂ)) : A (schwartzAvg φ ψ) = schwartzAvg φ (A ψ) := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall 0).mp hc.isCompact.isBounded
  have ht : 0 ≤ max 0 R := le_max_left _ _
  have hb (x) (hx : φ x ≠ 0) : ‖x‖ ≤ max 0 R :=
    (mem_closedBall_zero_iff.mp (hR (subset_tsupport _ hx))).trans (le_max_right _ _)
  have hl := (A.continuous.tendsto _).comp (gridAvg_limit φ ψ ht hb)
  simp only [Function.comp_def,hA.grid] at hl
  exact tendsto_nhds_unique hl (gridAvg_limit φ (A ψ) ht hb)

theorem ActsByConvolution.average (hA : ActsByConvolution G A) (φ ψ : 𝓢(Space d,ℂ)) :
    A (schwartzAvg φ ψ) = schwartzAvg φ (A ψ) := by
  have he : EqOn (fun χ => A (schwartzAvg χ ψ)) (fun χ => schwartzAvg χ (A ψ))
      {χ : 𝓢(Space d,ℂ) | HasCompactSupport (⇑χ)} := fun _ hc => hA.average_compact hc ψ
  exact he.closure (A.continuous.comp (SchwartzMap.convolution_continuous_left _ ψ))
    (SchwartzMap.convolution_continuous_left _ (A ψ)) (dense_hasCompactSupport φ)

def symbolOperator (A : TestOperator d) : TestOperator d :=
  fourierCLM ℂ _ ∘L A ∘L fourierInvCLM ℂ _

theorem symbolOperator_apply (A : TestOperator d) (φ : 𝓢(Space d,ℂ)) :
    symbolOperator A φ = 𝓕 (A (𝓕⁻ φ)) := rfl

theorem schwartzAvg_swap (φ ψ : 𝓢(Space d,ℂ)) : schwartzAvg φ ψ = schwartzAvg ψ φ := by
  apply (fourierEquiv ℂ _).injective
  change 𝓕 (schwartzAvg φ ψ) = 𝓕 (schwartzAvg ψ φ)
  ext1 x
  rw [schwartzAvg_fourier,schwartzAvg_fourier,smul_eq_mul,smul_eq_mul,mul_comm]

theorem ActsByConvolution.diagonal (hA : ActsByConvolution G A) (φ ψ : 𝓢(Space d,ℂ))
    (x : Space d) : φ x * symbolOperator A ψ x = ψ x * symbolOperator A φ x := by
  have e : schwartzAvg (𝓕⁻ φ) (A (𝓕⁻ ψ)) = schwartzAvg (𝓕⁻ ψ) (A (𝓕⁻ φ)) := by
    rw [← hA.average,← hA.average,schwartzAvg_swap]
  have he := congrArg (fun f : 𝓢(Space d,ℂ) => 𝓕 f x) e
  simpa only [schwartzAvg_fourier,fourier_fourierInv_eq,smul_eq_mul,symbolOperator_apply]
    using he

end BJ2026
