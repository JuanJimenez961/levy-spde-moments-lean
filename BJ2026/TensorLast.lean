module

public import BJ2026.PoissonSpace

/-!
# Splitting the last argument of an ordered tensor
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SigmaFinite μ] {n : ℕ}

def splitLast (Z : Type*) [MeasurableSpace Z] (n : ℕ) :
    (Fin (n+1) → Z) ≃ᵐ (Fin n → Z) × Z :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => Z) (Fin.last n)).trans MeasurableEquiv.prodComm

theorem splitLast_apply (x : Fin (n+1) → Z) :
    splitLast Z n x = (x ∘ Fin.castSucc,x (Fin.last n)) := by
  change ((fun i : Fin n => x ((Fin.last n).succAbove i)), x (Fin.last n)) = _
  rw [Fin.succAbove_last]
  rfl

theorem splitLast_mp (μ : Measure Z) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (splitLast Z n) (tensorMeasure μ (n+1)) ((tensorMeasure μ n).prod μ) :=
  Measure.measurePreserving_swap.comp
    (measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last n))

def tensorAppend (v : Lp ℝ 2 μ) : Tensor μ n →L[ℝ] Tensor μ (n+1) :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (splitLast_mp μ n)).toContinuousLinearMap.comp (tensorLeft v)

theorem tensorAppend_ae (f : Tensor μ n) (v : Lp ℝ 2 μ) :
    ⇑(tensorAppend v f) =ᵐ[tensorMeasure μ (n+1)]
      fun x => f (x ∘ Fin.castSucc)*v (x (Fin.last n)) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving (tensorPair f v) (splitLast_mp μ n),
    (splitLast_mp μ n).quasiMeasurePreserving.ae (tensorPair_ae f v)] with x hx hy
  exact hx.trans (hy.trans (by rw [splitLast_apply]))

theorem permute_append (f : Tensor μ n) (v : Lp ℝ 2 μ) (σ : Equiv.Perm (Fin n)) :
    permute (fixLast σ) (tensorAppend v f) = tensorAppend v (permute σ f) := by
  have h : QuasiMeasurePreserving (fun x : Fin (n+1) → Z => x ∘ Fin.castSucc)
      (tensorMeasure μ (n+1)) (tensorMeasure μ n) := by
    have hh := Measure.quasiMeasurePreserving_fst.comp (splitLast_mp μ n).quasiMeasurePreserving
    simpa only [Function.comp_def,splitLast_apply] using hh
  apply Lp.ext
  filter_upwards [permute_ae (fixLast σ) (tensorAppend v f),
    (tensor_reindex μ (fixLast σ)).quasiMeasurePreserving.ae (tensorAppend_ae f v),
    tensorAppend_ae (permute σ f) v,h.ae (permute_ae σ f)] with x ha hb hc hd
  have he : (x ∘ fixLast σ) ∘ Fin.castSucc = (x ∘ Fin.castSucc) ∘ σ := by
    funext i; simp
  rw [ha,hb,hc,hd,he]
  simp only [Function.comp_apply,fixLast_last]

theorem partialSym_append (f : Tensor μ n) (v : Lp ℝ 2 μ) :
    partialSym (tensorAppend v f) = tensorAppend v (sym f) := by
  rw [partialSym,sym,map_smul,map_sum]
  simp_rw [permute_append]

theorem regroup_inner {F : (Fin n → Z) × Z → ℝ}
    (hf : MemLp F 2 ((tensorMeasure μ n).prod μ)) (f : Tensor μ n) (v : Lp ℝ 2 μ) :
    ⟪tensorAppend v f,(hf.comp_measurePreserving (splitLast_mp μ n)).toLp _⟫ =
      ⟪tensorPair f v,hf.toLp _⟫ := by
  let U := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ (splitLast_mp μ n)
  have he : (hf.comp_measurePreserving (splitLast_mp μ n)).toLp _ = U (hf.toLp _) := by
    apply Lp.ext
    filter_upwards [(hf.comp_measurePreserving (splitLast_mp μ n)).coeFn_toLp,
      (splitLast_mp μ n).quasiMeasurePreserving.ae hf.coeFn_toLp,
      Lp.coeFn_compMeasurePreserving (hf.toLp _) (splitLast_mp μ n)] with x h₁ h₂ h₃
    exact h₁.trans (h₂.symm.trans h₃.symm)
  rw [he]
  exact U.inner_map_map _ _

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}

theorem FieldBox.rect_split (B : FieldBox ξ n) (x : Fin (n+1) → Mark d) :
    x ∈ B.rect ↔ (x ∘ Fin.castSucc) ∈ B.box.rect ∧ x (Fin.last n) ∈ B.free.region := by
  constructor
  · intro h
    refine ⟨fun i _ => ?_,?_⟩
    · simpa only [FieldBox.side_cast,Function.comp_apply] using h i.castSucc (mem_univ _)
    · simpa only [FieldBox.side_last] using h (Fin.last _) (mem_univ _)
  · rintro ⟨h,g⟩ i _
    cases i using Fin.lastCases with
    | last => dsimp only; rw [FieldBox.side_last]; exact g
    | cast i => dsimp only; rw [FieldBox.side_cast]; exact h i (mem_univ _)

theorem FieldBox.ordered_eq (B : FieldBox ξ n) :
    B.ordered = tensorAppend B.free.vector B.box.ordered := by
  have h₁ : ⇑B.ordered =ᵐ[tensorMeasure ξ.intensity (n+1)]
      B.rect.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have h₂ : ⇑B.box.ordered =ᵐ[tensorMeasure ξ.intensity n]
      B.box.rect.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have h₃ : ⇑B.free.vector =ᵐ[ξ.intensity]
      B.free.region.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have hm := (splitLast_mp ξ.intensity n).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [h₁,tensorAppend_ae B.box.ordered B.free.vector,
    (Measure.quasiMeasurePreserving_fst.comp hm).ae h₂,
    (Measure.quasiMeasurePreserving_snd.comp hm).ae h₃] with x hx hy hu hv
  simp only [Function.comp_apply,splitLast_apply] at hu hv
  rw [hx,hy,hu,hv]
  by_cases h : x ∘ Fin.castSucc ∈ B.box.rect <;>
    by_cases g : x (Fin.last n) ∈ B.free.region <;> simp [indicator,B.rect_split,h,g]

theorem FieldBox.kernel_eq (B : FieldBox ξ n) :
    B.kernel = tensorAppend B.free.vector B.box.kernel := by
  rw [FieldBox.kernel,B.ordered_eq,partialSym_append]
  rfl

variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [SFinite ν]

theorem inner_sections {Y : A × Z → ℝ} (hy : MemLp Y 2 (ν.prod μ)) (f : Lp ℝ 2 ν)
    (v : Lp ℝ 2 μ) :
    ⟪tensorPair f v,hy.toLp _⟫ =
      ∫ z, v z * ∫ x, f x * Y (x,z) ∂ν ∂μ := by
  have hp := product_memLp (Lp.memLp f) (Lp.memLp v)
  have hi : Integrable (fun z => f z.1 * v z.2 * Y z) (ν.prod μ) :=
    hp.integrable_mul hy
  rw [tensorPair,inner_toLp,integral_prod_symm _ hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by dsimp; ring)

end BJ2026
