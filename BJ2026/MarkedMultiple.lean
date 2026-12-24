module

public import BJ2026.FieldBox

/-!
# The multiple integral of an L² field kernel

The field expansion has the same n! normalization as the scalar
expansion of order n. Its last mark is integrated in the intensity
measure when taking the Hilbert space inner product.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {n m : ℕ}

def markCover (ξ : Noise d P) (j : ℕ) : MarkCell ξ where
  start := 0
  region := {a | 0 < stamp a} ∩ spanningSets ξ.intensity j
  meas := (measurableSet_lt measurable_const stamp_meas).inter (measurableSet_spanningSets _ _)
  finite := ne_top_of_le_ne_top (measure_spanningSets_lt_top _ _).ne
    (measure_mono inter_subset_right)
  future := fun _ h => h.1

theorem field_ordered_zero {f : Tensor ξ.intensity (n+1)}
    (h : ∀ B : FieldBox ξ n, ⟪B.ordered,f⟫ = 0) :
    ∀ᵐ x ∂tensorMeasure ξ.intensity (n+1), StrictMono (stamp ∘ (x ∘ Fin.castSucc)) →
      f x = 0 := by
  let box (q : Fin n → ℚ) (k : Fin n → ℕ) (j : ℕ) : FieldBox ξ n :=
    ⟨stripBox ξ q k,markCover ξ j⟩
  have H : ∀ᵐ x ∂tensorMeasure ξ.intensity (n+1),
      ∀ q k j, x ∈ (box q k j).rect → f x = 0 := by
    refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun k => ae_all_iff.mpr fun j => ?_
    let B := box q k j
    exact (ae_restrict_iff' B.rect_meas).mp (B.orthogonal_zero_on_box h)
  filter_upwards [tensor_stamp_pos ξ (n+1),H] with x hx he
  intro hs
  obtain ⟨q,k,hk⟩ := strip_cover ξ (fun _ => hx _) hs
  refine he q k (spanningSetsIndex ξ.intensity (x (Fin.last n))) (fun i _ => ?_)
  dsimp only
  cases i using Fin.lastCases with
  | last => rw [FieldBox.side_last]; exact ⟨hx _,mem_spanningSetsIndex _ _⟩
  | cast i => rw [FieldBox.side_cast]; exact hk i (mem_univ _)

theorem past_zero {f : Tensor ξ.intensity (n+1)} (hf : PastSymmetric f)
    (h : ∀ B : FieldBox ξ n, ⟪B.ordered,f⟫ = 0) : f = 0 := by
  have H : ∀ᵐ x ∂tensorMeasure ξ.intensity (n+1), ∀ σ : Equiv.Perm (Fin n),
      StrictMono (stamp ∘ ((x ∘ Fin.castSucc) ∘ σ)) → f x = 0 := by
    refine ae_all_iff.mpr fun σ => ?_
    have he := permute_ae (fixLast σ) f
    rw [hf _ (fixLast_last σ)] at he
    filter_upwards [he,(tensor_reindex ξ.intensity (fixLast σ)).quasiMeasurePreserving.ae
      (field_ordered_zero h)] with x hx hσ
    have e : (x ∘ Fin.castSucc) ∘ σ = (x ∘ fixLast σ) ∘ Fin.castSucc := by funext i; simp
    rw [e]
    exact fun hs => hx.trans (hσ hs)
  apply Lp.ext
  filter_upwards [H,tensor_stamp_injective ξ (n+1),
    Lp.coeFn_zero (μ := tensorMeasure ξ.intensity (n+1)) (p := 2) (E := ℝ)] with x hx hi hz
  have he : Function.Injective (stamp ∘ (x ∘ Fin.castSucc)) :=
    hi.comp (Fin.castSucc_injective n)
  obtain ⟨σ,hσ⟩ := sorted_stamp he
  exact (hx σ hσ).trans hz.symm

theorem past_dense {f : Tensor ξ.intensity (n+1)} (hf : PastSymmetric f) :
    f ∈ closedSpan (FieldBox.kernel (ξ := ξ) (n := n)) := by
  apply closedSpan_test
  intro g hg
  have he : partialSym g = 0 := by
    apply past_zero (past_partialSym g)
    intro B
    rw [real_inner_comm,← inner_partialSym (past_partialSym _),real_inner_comm,
      inner_partialSym (past_partialSym _)]
    exact hg B
  rw [← inner_partialSym hf,he,inner_zero_right]

theorem markedGram (ξ : Noise d P) (n : ℕ) :
    Gram (FieldBox.kernel (ξ := ξ) (n := n)) FieldBox.value (factorialWeight n) :=
  ⟨factorialWeight_pos n,FieldBox.gram⟩

def markedMultiple (ξ : Noise d P) (n : ℕ) :
    Tensor ξ.intensity (n+1) →L[ℝ] Lp ℝ 2 (P.prod ξ.intensity) :=
  (markedGram ξ n).realize

theorem markedMultiple_box (A : FieldBox ξ n) : markedMultiple ξ n A.kernel = A.value :=
  (markedGram ξ n).realize_generator A

theorem markedMultiple_mem (f : Tensor ξ.intensity (n+1)) :
    markedMultiple ξ n f ∈ closedSpan (FieldBox.value (ξ := ξ) (n := n)) :=
  (markedGram ξ n).realize_mem f

theorem markedMultiple_orthogonal {f : Tensor ξ.intensity (n+1)}
    {g : Tensor ξ.intensity (m+1)} (hne : n ≠ m) :
    ⟪markedMultiple ξ n f,markedMultiple ξ m g⟫ = 0 :=
  span_orthogonal (fun i j => FieldBox.orthogonal i j hne)
    (markedMultiple_mem f) (markedMultiple_mem g)

theorem markedMultiple_isometry {f g : Tensor ξ.intensity (n+1)}
    (hf : PastSymmetric f) (hg : PastSymmetric g) :
    ⟪markedMultiple ξ n f,markedMultiple ξ n g⟫ = factorialWeight n * ⟪f,g⟫ :=
  (markedGram ξ n).realize_inner (past_dense hf) (past_dense hg)

end BJ2026
