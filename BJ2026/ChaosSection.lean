module

public import BJ2026.MarkedSection

/-!
# The chaos expansion and Malliavin derivative at almost every mark
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n m : ℕ} {V : Lp ℝ 2 (P.prod ξ.intensity)} {X : Lp ℝ 2 P}
    {q : Tensor ξ.intensity (n+1)}

theorem FieldBox.coefficients (B : FieldBox ξ m) :
    fieldKernels ξ B.value = Pi.single m B.kernel := by
  rw [← markedMultiple_box]
  exact single_field (past_partialSym _)

theorem TimeBox.coefficients (B : TimeBox ξ m) :
    scalarKernels ξ B.value = Pi.single m B.kernel := by
  rw [← multiple_box]
  exact single_scalar (symmetric_sym _)

theorem FieldBox.section_coefficient (B : FieldBox ξ m) (n : ℕ) :
    ∀ᵐ z ∂ξ.intensity, coefficient ξ n (leftSection B.value z) =
      tensorSection (fieldKernels ξ B.value n) z := by
  filter_upwards [B.section_value,B.section_kernel,
    section_zero (tensorMeasure ξ.intensity n) ξ.intensity] with z hv hk hz
  rw [hv,map_smul]
  change B.free.vector z • scalarKernels ξ B.box.value n = _
  rw [B.box.coefficients,B.coefficients]
  by_cases he : n = m
  · subst n
    rw [Pi.single_eq_same,Pi.single_eq_same,hk]
  · rw [Pi.single_eq_of_ne he,Pi.single_eq_of_ne he,smul_zero,tensorSection,map_zero,hz]

theorem fieldKernels_section (h : V ∈ fieldSpace ξ) :
    ∀ᵐ z ∂ξ.intensity, ∀ n : ℕ, scalarKernels ξ (leftSection V z) n =
      tensorSection (fieldKernels ξ V n) z := by
  let _ := ξ.isProbability
  refine ae_all_iff.mpr fun n => section_extension (F := ContinuousLinearMap.id ℝ _)
    (G := (separateLast ξ.intensity n).comp (fieldCoefficient ξ n))
    (T := coefficient ξ n) ?_ h
  rintro ⟨m,B⟩
  exact B.section_coefficient n

theorem poisson_marked_section (h : V ∈ fieldSpace ξ) :
    ∀ᵐ z ∂ξ.intensity, HasSum (fun n => multiple ξ n
      (tensorSection (fieldKernels ξ V n) z)) (leftSection V z) := by
  filter_upwards [field_scalar_section h,fieldKernels_section h] with z hm he
  exact (poisson_expansion hm).congr (fun _ => Finset.sum_congr rfl fun n _ => congrArg _ (he n))

theorem tensorSection_smul {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SigmaFinite μ]
    (f : Tensor μ (n+1)) (r : ℝ) :
    ∀ᵐ z ∂μ, tensorSection (r • f) z = r • tensorSection f z := by
  simp only [tensorSection,map_smul]
  exact section_smul _ _

/-- For almost every mark the derivative series converges in scalar L². -/
theorem MalliavinDomain.hasSum_section (h : MalliavinDomain ξ X) :
    ∀ᵐ z ∂ξ.intensity, HasSum (fun n : ℕ => (n+1:ℝ) • multiple ξ n
      (tensorSection (scalarKernels ξ X (n+1)) z)) (leftSection (mallDerivative ξ X) z) := by
  have he := poisson_marked_section (expandField_mem h.derivative)
  rw [kernels_expandField h.derivative] at he
  filter_upwards [he,ae_all_iff.mpr (fun n : ℕ =>
    tensorSection_smul (scalarKernels ξ X (n+1)) (n+1:ℝ))] with z hz hs
  refine hz.congr fun _ => Finset.sum_congr rfl fun n _ => ?_
  simp only [mallD,hs n,map_smul]

end BJ2026
