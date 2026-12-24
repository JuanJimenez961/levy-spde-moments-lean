module

public import BJ2026.DisjointVoid

/-!
# The multiple integral of a tensor of disjoint indicators
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n : ℕ} {ι : Type*} [Fintype ι] {B : ι → MarkCell ξ}
    {A : Fin n → MarkCell ξ}

def markRect (A : Fin n → MarkCell ξ) := univ.pi (fun i => (A i).region)

theorem markRect_meas (A : Fin n → MarkCell ξ) : MeasurableSet (markRect A) :=
  MeasurableSet.univ_pi fun i => (A i).meas

theorem markRect_finite (A : Fin n → MarkCell ξ) :
    tensorMeasure ξ.intensity n (markRect A) ≠ ∞ := by
  rw [markRect,tensorMeasure,Measure.pi_pi]
  exact ENNReal.prod_ne_top fun i _ => (A i).finite

def cellTensor (A : Fin n → MarkCell ξ) : Tensor ξ.intensity n :=
  indicatorConstLp 2 (markRect_meas A) (markRect_finite A) (1:ℝ)

theorem cellTensor_inner (A : Fin n → MarkCell ξ) (D : MarkCell ξ) :
    ⟪cellTensor A,D.powerKernel n⟫ =
      ∏ i, (ξ.intensity ((A i).region ∩ D.region)).toReal := by
  have e : markRect A ∩ D.cube n = univ.pi (fun i => (A i).region ∩ D.region) := by
    ext x
    simp [markRect,MarkCell.cube,Set.mem_pi,forall_and]
  rw [cellTensor,MarkCell.powerKernel,inner_indicator_pair,e,tensorMeasure,Measure.pi_pi,
    ENNReal.toReal_prod]

theorem scalar_void_ext {X Y : Lp ℝ 2 P} (hx : X ∈ scalarSpace ξ) (hy : Y ∈ scalarSpace ξ)
    (h : ∀ D : MarkCell ξ, ⟪X,D.voidVector⟫ = ⟪Y,D.voidVector⟫) : X = Y := by
  have hm : X - Y ∈ scalarSpace ξ := (scalarSpace ξ).sub_mem hx hy
  rw [scalarSpace_eq] at hm
  have hd : X - Y ∈ closedSpan (MarkCell.voidVector (ξ := ξ)) :=
    void_density ξ.measurable.comap_le (noise_from_void ξ) (fun D _ => generator_mem _ D) hm
  refine sub_eq_zero.mp (inner_self_eq_zero.mp (inner_zero_span (fun D => ?_) hd))
  rw [real_inner_comm,inner_sub_left,h D,sub_self]

/-- No order, separation in time, or boundedness of the time projections is required. -/
theorem multiple_disjoint (h : Separate A) :
    multiple ξ n (cellTensor A) = h.square.toLp _ := by
  refine scalar_void_ext (ξ := ξ) ((scalarSystem ξ).synth_total n (cellTensor A))
    (poisson_complete ξ ((cellCounts_noise A).stronglyMeasurable.aestronglyMeasurable.congr
      h.square.coeFn_toLp.symm)) fun D => ?_
  rw [D.pair_multiple,cellTensor_inner,real_inner_comm,MarkCell.voidVector,
    L2.inner_indicatorConstLp_one,integral_congr_ae (ae_restrict_of_ae h.square.coeFn_toLp),
    h.void_product,Finset.prod_neg,Finset.card_univ,Fintype.card_fin,mul_assoc]

theorem multiple_disjoint_ae (h : Separate A) :
    ⇑(multiple ξ n (cellTensor A)) =ᵐ[P] fun ω => ∏ i, ξ.centeredCount (A i).region ω := by
  rw [multiple_disjoint h]
  exact h.square.coeFn_toLp

end BJ2026
