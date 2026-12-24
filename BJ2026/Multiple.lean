module

public import BJ2026.TimeOrder

/-!
# Construction and isometry of the multiple compensated integral

Ordered rectangles determine a symmetric kernel. This proves that
their symmetrizations are total in the symmetric subspace. The counts
satisfy the same inner product identity on the generators.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {n m : ℕ}

theorem ordered_zero {f : Tensor ξ.intensity n}
    (h : ∀ B : TimeBox ξ n, ⟪B.ordered,f⟫ = 0) :
    ∀ᵐ x ∂tensorMeasure ξ.intensity n, StrictMono (stamp ∘ x) → f x = 0 := by
  have H : ∀ᵐ x ∂tensorMeasure ξ.intensity n, ∀ (q : Fin n → ℚ) (k : Fin n → ℕ),
      x ∈ (stripBox ξ q k).rect → f x = 0 := by
    refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun k => ?_
    let B := stripBox ξ q k
    exact (ae_restrict_iff' B.rect_meas).mp (B.orthogonal_zero_on_box h)
  filter_upwards [tensor_stamp_pos ξ n,H] with x hx he
  intro hs
  obtain ⟨q,k,hk⟩ := strip_cover ξ hx hs
  exact he q k hk

theorem symmetric_zero {f : Tensor ξ.intensity n} (hf : Symmetric f)
    (h : ∀ B : TimeBox ξ n, ⟪B.ordered,f⟫ = 0) : f = 0 := by
  have H : ∀ᵐ x ∂tensorMeasure ξ.intensity n, ∀ σ : Equiv.Perm (Fin n),
      StrictMono (stamp ∘ (x ∘ σ)) → f x = 0 := by
    refine ae_all_iff.mpr fun σ => ?_
    have he := permute_ae σ f
    rw [hf σ] at he
    filter_upwards [he,(tensor_reindex ξ.intensity σ).quasiMeasurePreserving.ae (ordered_zero h)]
      with x hx hσ
    exact fun hs => hx.trans (hσ hs)
  apply Lp.ext
  filter_upwards [H,tensor_stamp_injective ξ n,Lp.coeFn_zero (μ := tensorMeasure ξ.intensity n)
    (p := 2) (E := ℝ)] with x hx hi hz
  obtain ⟨σ,hσ⟩ := sorted_stamp hi
  exact (hx σ hσ).trans hz.symm

theorem symmetric_dense {f : Tensor ξ.intensity n} (hf : Symmetric f) :
    f ∈ closedSpan (TimeBox.kernel (ξ := ξ) (n := n)) := by
  apply closedSpan_test
  intro g hg
  have he : sym g = 0 := by
    apply symmetric_zero (symmetric_sym g)
    intro B
    rw [← inner_sym_sym,inner_sym (symmetric_sym _)]
    exact hg B
  rw [← inner_sym hf,he,inner_zero_right]

theorem multipleGram (ξ : Noise d P) (n : ℕ) :
    Gram (TimeBox.kernel (ξ := ξ) (n := n)) TimeBox.value (factorialWeight n) :=
  ⟨factorialWeight_pos n,TimeBox.gram⟩

/-- Continuous multiple integral on L² of n marks. The normalization is
fixed by the unscaled products of the compensated counts. -/
def multiple (ξ : Noise d P) (n : ℕ) : Tensor ξ.intensity n →L[ℝ] Lp ℝ 2 P :=
  (multipleGram ξ n).realize

theorem multiple_box (A : TimeBox ξ n) : multiple ξ n A.kernel = A.value :=
  (multipleGram ξ n).realize_generator A

theorem multiple_mem (f : Tensor ξ.intensity n) :
    multiple ξ n f ∈ closedSpan (TimeBox.value (ξ := ξ) (n := n)) :=
  (multipleGram ξ n).realize_mem f

theorem multiple_orthogonal {f : Tensor ξ.intensity n} {g : Tensor ξ.intensity m}
    (hne : n ≠ m) : ⟪multiple ξ n f,multiple ξ m g⟫ = 0 :=
  span_orthogonal (fun i j => TimeBox.value_orthogonal i j hne) (multiple_mem f) (multiple_mem g)

theorem multiple_isometry {f g : Tensor ξ.intensity n} (hf : Symmetric f) (hg : Symmetric g) :
    ⟪multiple ξ n f,multiple ξ n g⟫ = factorialWeight n * ⟪f,g⟫ :=
  (multipleGram ξ n).realize_inner (symmetric_dense hf) (symmetric_dense hg)

theorem multiple_sym (f : Tensor ξ.intensity n) : multiple ξ n (sym f) = multiple ξ n f := by
  let K := closedSpan (TimeBox.kernel (ξ := ξ) (n := n))
  have hs : sym f ∈ K := symmetric_dense (symmetric_sym _)
  have horth : f - sym f ∈ Kᗮ := by
    apply (Submodule.mem_orthogonal K _).mpr
    intro x hx
    refine inner_zero_span (fun i => ?_) hx
    rw [TimeBox.kernel,inner_sub_right,inner_sym (symmetric_sym _),sub_self]
  have e : sym f = K.starProjection f := (Submodule.eq_starProjection_of_mem_orthogonal hs horth).symm
  have ep : K.orthogonalProjectionOnto (sym f) = K.orthogonalProjectionOnto f := by
    let y : K := ⟨sym f,hs⟩
    change K.orthogonalProjectionOnto (y : Tensor ξ.intensity n) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact Subtype.ext e
  exact congrArg (extendIntegral (multipleGram ξ n).bounded) ep

theorem multiple_ordered (A : TimeBox ξ n) : multiple ξ n A.ordered = A.value :=
  (multiple_sym A.ordered).symm.trans (multiple_box A)

end BJ2026
