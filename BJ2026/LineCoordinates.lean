module

public import BJ2026.Phase
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The line and Euclidean product coordinates
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {k f : Fin d → Space 1 → ℝ} {h g : Fin d → Space 1 → ℂ}
  {K F G H : Space d → ℂ} {u : ℕ → 𝓢(Space 1,ℂ)}

def linePoint : ℝ ≃ₗᵢ[ℝ] Space 1 where
  toFun a := WithLp.toLp 2 fun _ => a
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext i; exact congrArg x.ofLp (Subsingleton.elim 0 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' a := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_unique]
    rfl

def axisPoint (i : Fin d) (x : Space d) := linePoint (x i)

theorem axisPoint_cont (i : Fin d) : Continuous (axisPoint i) :=
  linePoint.continuous.comp (PiLp.continuous_apply _ _ i)

theorem axisPoint_norm (i : Fin d) (x : Space d) : ‖axisPoint i x‖ ≤ ‖x‖ :=
  (linePoint.norm_map _).trans_le (PiLp.norm_apply_le x i)

theorem axisPoint_sub (i : Fin d) (x y : Space d) :
    axisPoint i (x-y) = axisPoint i x - axisPoint i y := map_sub linePoint _ _

theorem axisPoint_add (i : Fin d) (x y : Space d) :
    axisPoint i (x+y) = axisPoint i x + axisPoint i y := map_add linePoint _ _

def tensorFn {E : Type*} [CommMonoid E] (p : Fin d → Space 1 → E) (x : Space d) :=
  ∏ i, p i (axisPoint i x)

theorem tensorFn_meas {E : Type*} [CommMonoid E] [MeasurableSpace E] [MeasurableMul₂ E]
    {p : Fin d → Space 1 → E} (hm : ∀ i, Measurable (p i)) :
    Measurable (tensorFn p) :=
  Finset.measurable_prod _ fun i _ => (hm i).comp (axisPoint_cont i).measurable

theorem tensorFn_integral {𝕜 : Type*} [RCLike 𝕜] (p : Fin d → Space 1 → 𝕜) :
    (∫ x, tensorFn p x) = ∏ i, ∫ x, p i x := by
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm _
  rw [← he.integral_comp' (tensorFn p)]
  change (∫ x : Fin d → ℝ, ∏ i, (p i ∘ linePoint) (x i)) = _
  rw [integral_fintype_prod_volume_eq_prod (fun i => p i ∘ linePoint)]
  exact Finset.prod_congr rfl fun i _ =>
    linePoint.measurePreserving.integral_comp linePoint.toHomeomorph.measurableEmbedding _

theorem tensorFn_integrable {𝕜 : Type*} [RCLike 𝕜] {p : Fin d → Space 1 → 𝕜}
    (hi : ∀ i, Integrable (p i)) : Integrable (tensorFn p) := by
  have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  exact (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
    (Integrable.fintype_prod (μ := fun _ : Fin d => volume)
      (f := fun i => p i ∘ linePoint) (fun i =>
        (linePoint.measurePreserving.integrable_comp (hi i).aestronglyMeasurable).mpr (hi i)))

theorem phase_product (x y : Space d) :
    phase x y = ∏ i, phase (axisPoint i x) (axisPoint i y) := by
  simp only [phase,axisPoint,LinearIsometryEquiv.inner_map_map,PiLp.inner_apply,
    ← Finset.sum_neg_distrib,Real.fourierChar_apply,Finset.mul_sum,Complex.ofReal_sum,
    Finset.sum_mul,Complex.exp_sum]

end BJ2026
