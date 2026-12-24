module

public import BJ2026.GreenTranspose
public import Mathlib.Analysis.Fourier.Convolution

/-!
# Convolution and finite averages of translates commute with the Schwartz derivative
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {d : ℕ} {k n : ℕ} {φ ψ : 𝓢(Space d,ℂ)} {u v x y : Space d}
    {R C : ℝ} {q : SimpleFunc (Space d) (Space d)}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : 𝓢(Space d,F)}

def schwartzAvg (φ : 𝓢(Space d,ℂ)) (f : 𝓢(Space d,F)) :=
  SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) φ f

theorem schwartzAvg_apply (φ : 𝓢(Space d,ℂ)) (f : 𝓢(Space d,F)) (x : Space d) :
    schwartzAvg φ f x = ∫ y, φ y • f (x-y) := by
  rw [schwartzAvg,SchwartzMap.convolution_apply]
  rfl

theorem schwartzAvg_fourier (φ : 𝓢(Space d,ℂ)) (f : 𝓢(Space d,F)) (x : Space d) :
    𝓕 (schwartzAvg φ f) x = 𝓕 φ x • 𝓕 f x := by
  rw [schwartzAvg,fourier_convolution,pairing_apply_apply,ContinuousLinearMap.lsmul_apply]

theorem schwartzAvg_deriv (φ : 𝓢(Space d,ℂ)) (f : 𝓢(Space d,F)) :
    fderivCLM ℂ (Space d) F (schwartzAvg φ f) =
      schwartzAvg φ (fderivCLM ℂ (Space d) F f) := by
  apply (fourierEquiv ℂ _).injective
  change 𝓕 (fderivCLM ℂ (Space d) F (schwartzAvg φ f)) =
    𝓕 (schwartzAvg φ (fderivCLM ℂ (Space d) F f))
  ext x y
  rw [schwartzAvg_fourier,fourier_fderivCLM_eq,fourier_fderivCLM_eq]
  simp only [smul_apply,smulRightCLM_apply_apply,schwartzAvg_fourier,
    ContinuousLinearMap.smulRight_apply]
  simp only [smul_comm (𝓕 φ x)]

def gridAvg (q : SimpleFunc (Space d) (Space d)) (φ : 𝓢(Space d,ℂ)) (f : 𝓢(Space d,F)) :=
  ∑ z ∈ q.range, (∫ y in q ⁻¹' {z}, φ y) • compSubConstCLM ℂ z f

omit [CompleteSpace F] in
theorem shift_deriv (x : Space d) (f : 𝓢(Space d,F)) :
    fderivCLM ℂ (Space d) F (compSubConstCLM ℂ x f) =
      compSubConstCLM ℂ x (fderivCLM ℂ (Space d) F f) := by
  ext1 z
  rw [fderivCLM_apply,compSubConstCLM_apply,fderivCLM_apply]
  change fderiv ℝ (fun z => f (z-x)) z = _
  exact ((f.differentiableAt (x := z-x)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x)).fderiv

omit [CompleteSpace F] in
theorem gridAvg_deriv (q : SimpleFunc (Space d) (Space d)) (φ : 𝓢(Space d,ℂ))
    (f : 𝓢(Space d,F)) :
    fderivCLM ℂ (Space d) F (gridAvg q φ f) =
      gridAvg q φ (fderivCLM ℂ (Space d) F f) := by
  simp only [gridAvg,map_sum,map_smul,shift_deriv]

theorem gridAvg_apply (q : SimpleFunc (Space d) (Space d)) (φ : 𝓢(Space d,ℂ))
    (f : 𝓢(Space d,F)) (x : Space d) :
    gridAvg q φ f x = ∫ y, φ y • f (x-q y) := by
  classical
  let W (z : Space d) := (q ⁻¹' {z}).indicator fun y => φ y • f (x-z)
  have hi (z : Space d) : Integrable (W z) :=
    (φ.integrable.smul_const _).indicator (q.measurableSet_fiber z)
  have e : (fun y => φ y • f (x-q y)) = fun y => ∑ z ∈ q.range, W z y := by
    funext y
    rw [Finset.sum_eq_single_of_mem (q y) (q.mem_range_self y)]
    · simp [W]
    intro z _ hne
    simp [W,Ne.symm hne]
  rw [e,integral_finsetSum _ (fun z _ => hi z),gridAvg,_root_.sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_apply,compSubConstCLM_apply]
  unfold W
  rw [integral_indicator (q.measurableSet_fiber z),integral_smul_const]

end BJ2026
