module

public import BJ2026.SectionExtension
public import BJ2026.TensorLast
public import BJ2026.SimpleDivergence

/-!
# Evaluation in the last mark of a multiple Poisson integral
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

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SigmaFinite μ]

def separateLast (μ : Measure Z) [SigmaFinite μ] (n : ℕ) :
    Tensor μ (n+1) →L[ℝ] Lp ℝ 2 ((tensorMeasure μ n).prod μ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ ((splitLast_mp μ n).symm _)).toContinuousLinearMap

def tensorSection (f : Tensor μ (n+1)) (z : Z) : Tensor μ n :=
  leftSection (separateLast μ n f) z

theorem tensorSection_ae (f : Tensor μ (n+1)) :
    ∀ᵐ z ∂μ, ⇑(tensorSection f z) =ᵐ[tensorMeasure μ n]
      fun x => f ((splitLast Z n).symm (x,z)) := by
  filter_upwards [section_ae (separateLast μ n f),
    ae_section (Lp.coeFn_compMeasurePreserving f ((splitLast_mp μ n).symm _))] with z h g
  filter_upwards [h,g] with a ha ga
  exact ha.trans ga

theorem tensorSection_append (f : Tensor μ n) (v : Lp ℝ 2 μ) :
    ∀ᵐ z ∂μ, tensorSection (tensorAppend v f) z = v z • f := by
  have he : separateLast μ n (tensorAppend v f) = tensorPair f v := by
    apply Lp.ext
    have hs := (splitLast_mp μ n).symm _
    filter_upwards [Lp.coeFn_compMeasurePreserving (tensorAppend v f) hs,
      hs.quasiMeasurePreserving.ae
        (Lp.coeFn_compMeasurePreserving (tensorPair f v) (splitLast_mp μ n))]
      with x hx hy
    exact hx.trans (hy.trans (by simp))
  simp only [tensorSection,he]
  exact section_tensor f v

theorem FieldBox.section_kernel (B : FieldBox ξ n) :
    ∀ᵐ z ∂ξ.intensity, tensorSection B.kernel z = B.free.vector z • B.box.kernel := by
  rw [B.kernel_eq]
  exact tensorSection_append _ _

theorem FieldBox.section_value (B : FieldBox ξ n) :
    ∀ᵐ z ∂ξ.intensity, leftSection B.value z = B.free.vector z • B.box.value := by
  let _ := ξ.isProbability
  exact section_tensor _ _

theorem markedMultiple_section (h : PastSymmetric q) :
    ∀ᵐ z ∂ξ.intensity, multiple ξ n (tensorSection q z) =
      leftSection (markedMultiple ξ n q) z := by
  let _ := ξ.isProbability
  refine section_extension (F := separateLast ξ.intensity n)
    (G := markedMultiple ξ n) (T := multiple ξ n) ?_ (past_dense h)
  intro B
  rw [markedMultiple_box]
  filter_upwards [B.section_kernel,B.section_value] with z hk hv
  change multiple ξ n (tensorSection B.kernel z) = _
  rw [hk,map_smul,multiple_box,hv]

theorem field_scalar_section (h : V ∈ fieldSpace ξ) :
    ∀ᵐ z ∂ξ.intensity, leftSection V z ∈ scalarSpace ξ := by
  let _ := ξ.isProbability
  refine section_mem_closedSpan (F := ContinuousLinearMap.id ℝ _) (scalarSpace ξ)
    (scalarSystem ξ).total_closed ?_ h
  rintro ⟨j,B⟩
  filter_upwards [B.section_value] with z hz
  change leftSection B.value z ∈ _
  rw [hz]
  exact (scalarSpace ξ).smul_mem _ ((scalarSystem ξ).total_gen _ _)

end BJ2026
