module

public import BJ2026.SectionNorm
public import BJ2026.Gram

/-!
# Bounded operators acting on almost every section
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} {ρ : Measure C} [SFinite μ] [SFinite ν] [SFinite ρ]
    {X Y : Lp ℝ 2 (μ.prod ν)} {W : Lp ℝ 2 (ρ.prod ν)}

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E →L[ℝ] Lp ℝ 2 (μ.prod ν)} {G : E →L[ℝ] Lp ℝ 2 (ρ.prod ν)}
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ρ} {u : ι → E} {x : E}

theorem section_closed (F : E →L[ℝ] Lp ℝ 2 (μ.prod ν))
    (G : E →L[ℝ] Lp ℝ 2 (ρ.prod ν)) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ρ) :
    IsClosed {x | ∀ᵐ z ∂ν, T (leftSection (F x) z) = leftSection (G x) z} := by
  apply IsSeqClosed.isClosed
  intro V y h hy
  obtain ⟨i,hi,hu⟩ := section_subseq ((F.continuous.tendsto _).comp hy)
  obtain ⟨j,hj,hv⟩ := section_subseq ((G.continuous.tendsto _).comp (hy.comp hi.tendsto_atTop))
  have he (n) : ∀ᵐ z ∂ν, T (leftSection (F (V n)) z) = leftSection (G (V n)) z := h n
  filter_upwards [hu,hv,ae_all_iff.mpr he] with z hf hg he
  exact tendsto_nhds_unique (((T.continuous.tendsto _).comp (hf.comp hj.tendsto_atTop)).congr'
    (Eventually.of_forall fun n => he (i (j n)))) hg

theorem section_extension
    (h : ∀ i, ∀ᵐ z ∂ν, T (leftSection (F (u i)) z) = leftSection (G (u i)) z)
    (hx : x ∈ closedSpan u) :
    ∀ᵐ z ∂ν, T (leftSection (F x) z) = leftSection (G x) z := by
  refine closedSpan_induction (p := fun y => ∀ᵐ z ∂ν,
    T (leftSection (F y) z) = leftSection (G y) z) h ?_ ?_ ?_ (section_closed F G T) hx
  · rw [map_zero,map_zero]
    filter_upwards [section_zero μ ν,section_zero ρ ν] with z h₁ h₂
    rw [h₁,h₂,map_zero]
  · intro a b ha hb
    rw [map_add,map_add]
    filter_upwards [ha,hb,section_add (F a) (F b),section_add (G a) (G b)] with z h₁ h₂ hf hg
    rw [hf,hg,map_add,h₁,h₂]
  · intro r a ha
    rw [map_smul,map_smul]
    filter_upwards [ha,section_smul r (F a),section_smul r (G a)] with z h₁ hf hg
    rw [hf,hg,map_smul,h₁]

theorem section_mem_closedSpan (K : Submodule ℝ (Lp ℝ 2 μ))
    (hk : IsClosed (K : Set (Lp ℝ 2 μ))) (hu : ∀ i, ∀ᵐ z ∂ν, leftSection (F (u i)) z ∈ K)
    (hx : x ∈ closedSpan u) :
    ∀ᵐ z ∂ν, leftSection (F x) z ∈ K := by
  refine closedSpan_induction (p := fun y => ∀ᵐ z ∂ν, leftSection (F y) z ∈ K)
    hu ?_ ?_ ?_ ?_ hx
  · rw [map_zero]
    exact (section_zero μ ν).mono fun z hz => hz.symm ▸ K.zero_mem
  · intro a b ha hb
    rw [map_add]
    filter_upwards [ha,hb,section_add (F a) (F b)] with z h₁ h₂ hf
    rw [hf]
    exact K.add_mem h₁ h₂
  · intro r a ha
    rw [map_smul]
    filter_upwards [ha,section_smul r (F a)] with z h₁ hf
    rw [hf]
    exact K.smul_mem _ h₁
  · apply IsSeqClosed.isClosed
    intro V y h hy
    have he (n) : ∀ᵐ z ∂ν, leftSection (F (V n)) z ∈ K := h n
    obtain ⟨i,_,hi⟩ := section_subseq ((F.continuous.tendsto _).comp hy)
    filter_upwards [hi,ae_all_iff.mpr he] with z hf hg
    exact hk.mem_of_tendsto hf (Eventually.of_forall fun n => hg (i n))

end BJ2026
