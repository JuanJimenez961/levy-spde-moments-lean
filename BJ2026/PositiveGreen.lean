module

public import BJ2026.RapidMultiplier
public import BJ2026.RealGreen
public import BJ2026.RapidDistribution

/-!
# Positive Green distributions and their rapidly decreasing measures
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

variable {μ : Measure (Space d)} {F : ℝ → Space d → ℂ} {U : ℝ → 𝓢'(Space d,ℂ)}

/-- Restriction to real tests followed by the real part. -/
def realRestriction (G : 𝓢'(Space d,ℂ)) : 𝓢(Space d,ℝ) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((G.restrictScalars ℝ).comp (postcompCLM Complex.ofRealCLM))

theorem RapidConvolver.real (H : RapidConvolver G) :
    RapidDistribution (realRestriction G) := by
  obtain ⟨A,hA⟩ := H
  intro φ hc
  refine ⟨postcompCLM Complex.reCLM (A (postcompCLM Complex.ofRealCLM φ)),fun x => ?_⟩
  have e : translateReflect x (postcompCLM Complex.ofRealCLM φ) =
      postcompCLM Complex.ofRealCLM (reflectedTest φ hc x) := by
    ext1 y
    rw [translateReflect_apply]
    rfl
  exact congrArg Complex.re ((hA _ x).trans (congrArg G e))

theorem RealDistribution.restrict (hG : RealDistribution G) (φ : 𝓢(Space d,ℝ)) :
    G (postcompCLM Complex.ofRealCLM φ) = (realRestriction G φ : ℂ) := by
  symm
  refine (Complex.conj_eq_iff_re (z := G (postcompCLM Complex.ofRealCLM φ))).mp ?_
  rw [← hG]
  apply congrArg G
  ext1 x
  rw [barTest_apply]
  exact Complex.conj_ofReal _

theorem RealDistribution.represent (hG : RealDistribution G) [IsFiniteMeasure μ]
    (he : ∀ φ : 𝓢(Space d,ℝ), realRestriction G φ = ∫ x, φ x ∂μ) (φ : 𝓢(Space d,ℂ)) :
    G φ = ∫ x, φ x ∂μ := by
  have e : φ = postcompCLM Complex.ofRealCLM (postcompCLM Complex.reCLM φ) +
      Complex.I • postcompCLM Complex.ofRealCLM (postcompCLM Complex.imCLM φ) := by
    ext1 x
    change φ x = ((φ x).re : ℂ) + Complex.I * ((φ x).im : ℂ)
    rw [mul_comm,Complex.re_add_im]
  calc
    G φ = _ := congrArg G e
    _ = _ := by
      rw [map_add,map_smul,hG.restrict,hG.restrict,he,he,smul_eq_mul]
      have hi := φ.integrable (μ := μ)
      change ((∫ x, (φ x).re ∂μ : ℝ) : ℂ) + Complex.I *
        ((∫ x, (φ x).im ∂μ : ℝ) : ℂ) = _
      have hr : (∫ x, (φ x).re ∂μ) = (∫ x, φ x ∂μ).re := integral_re hi
      have hi' : (∫ x, (φ x).im ∂μ) = (∫ x, φ x ∂μ).im := integral_im hi
      rw [hr,hi',mul_comm,Complex.re_add_im]

theorem RapidConvolver.measure (H : RapidConvolver G) (hG : RealDistribution G)
    (hp : PositiveOnTests (realRestriction G)) :
    ∃ μ : Measure (Space d), μ.Regular ∧ RapidMeasure μ ∧
      ∀ φ : 𝓢(Space d,ℂ), G φ = ∫ x, φ x ∂μ := by
  obtain ⟨μ,hμ,hr,he⟩ := H.real.measure hp
  let _ := hr.finite
  exact ⟨μ,hμ,hr,hG.represent he⟩

end BJ2026
