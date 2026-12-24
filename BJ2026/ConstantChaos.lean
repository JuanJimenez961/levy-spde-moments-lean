module

public import BJ2026.ChaosSection
public import BJ2026.ProjectedKernel

/-!
# Order zero of the scalar and field chaos expansions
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

theorem TimeBox.value_zero (B : TimeBox ξ 0) :
    ⇑B.value =ᵐ[P] fun _ => (1:ℝ) := by
  filter_upwards [B.counts_mem.coeFn_toLp] with ω h
  simpa only [TimeBox.value,counts,Fin.prod_univ_zero] using! h

theorem TimeBox.ordered_zero (B : TimeBox ξ 0) :
    ⇑B.ordered =ᵐ[tensorMeasure ξ.intensity 0] fun _ => (1:ℝ) := by
  have he : ⇑B.ordered =ᵐ[tensorMeasure ξ.intensity 0] B.rect.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn
  exact he.mono fun x hx => hx.trans (indicator_of_mem (show x ∈ B.rect from
    fun i => Fin.elim0 i) _)

theorem TimeBox.inner_zero (B : TimeBox ξ 0) (X : Lp ℝ 2 P) :
    ⟪B.value,X⟫ = ∫ ω, X ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae (B.value_zero.mono fun ω h => ?_)
  simp [h]

theorem multiple_constant (ξ : Noise d P) (c : ℝ) :
    ⇑(multiple ξ 0 (c • (TimeBox.emptyBox ξ).ordered)) =ᵐ[P] fun _ => c := by
  rw [map_smul,multiple_ordered]
  filter_upwards [Lp.coeFn_smul c (TimeBox.emptyBox ξ).value,(TimeBox.emptyBox ξ).value_zero]
    with ω h he
  rw [h,Pi.smul_apply,he,smul_eq_mul,mul_one]

theorem scalarKernels_zero (ξ : Noise d P) (X : Lp ℝ 2 P) :
    scalarKernels ξ X 0 = (∫ ω, X ω ∂P) • (TimeBox.emptyBox ξ).ordered := by
  let _ := ξ.isProbability
  refine sub_eq_zero.mp (symmetric_zero (fun σ => ?_) (fun B => ?_))
  · rw [show σ = 1 from Subsingleton.elim _ _,permute_one]
  · have he : ⟪B.ordered,scalarKernels ξ X 0⟫ = ∫ ω, X ω ∂P := by
      have hh := B.test_coeff X
      have hk : B.kernel = B.ordered :=
        sym_of_symmetric (fun σ => by rw [show σ = 1 from Subsingleton.elim _ _,permute_one])
      rw [B.inner_zero,hk,show factorialWeight 0 = 1 by simp [factorialWeight],one_mul] at hh
      exact hh.symm
    rw [inner_sub_right,he,real_inner_smul_right,← B.ordered_gram,B.inner_zero,
      integral_congr_ae (TimeBox.emptyBox ξ).value_zero]
    simp

theorem scalarKernels_zero_ae (ξ : Noise d P) (X : Lp ℝ 2 P) :
    ⇑(scalarKernels ξ X 0) =ᵐ[tensorMeasure ξ.intensity 0] fun _ => ∫ ω, X ω ∂P := by
  rw [scalarKernels_zero]
  filter_upwards [Lp.coeFn_smul (∫ ω, X ω ∂P) (TimeBox.emptyBox ξ).ordered,
    (TimeBox.emptyBox ξ).ordered_zero] with x h he
  rw [h,Pi.smul_apply,he,smul_eq_mul,mul_one]

theorem fieldKernels_zero_section (h : V ∈ fieldSpace ξ) :
    ∀ᵐ z ∂ξ.intensity, ∀ᵐ x ∂tensorMeasure ξ.intensity 0,
      fieldKernels ξ V 0 ((splitLast _ 0).symm (x,z)) = ∫ ω, V (ω,z) ∂P := by
  let _ := ξ.isProbability
  filter_upwards [fieldKernels_section h,tensorSection_ae (fieldKernels ξ V 0),section_ae V]
    with z he hk hv
  rw [← he 0] at hk
  rw [← integral_congr_ae hv]
  exact hk.symm.trans (scalarKernels_zero_ae _ _)

theorem fieldKernels_zero_ae (h : V ∈ fieldSpace ξ) :
    ⇑(fieldKernels ξ V 0) =ᵐ[tensorMeasure ξ.intensity 1]
      fun x => ∫ ω, V (ω,x 0) ∂P := by
  let _ := ξ.isProbability
  let Y := fieldKernels ξ V 0
  let m := tensorMeasure ξ.intensity 0
  let S := splitLast (Mark d) 0
  have hm : Measurable (fun z => ∫ ω, V (ω,z) ∂P) :=
    (Lp.stronglyMeasurable V).integral_prod_left'.measurable
  have hg : MeasurableSet {p | Y (S.symm p) = ∫ ω, V (ω,p.2) ∂P} :=
    measurableSet_eq_fun ((Lp.stronglyMeasurable Y).measurable.comp S.symm.measurable)
      (hm.comp measurable_snd)
  have he : ∀ᵐ p ∂m.prod ξ.intensity, Y (S.symm p) = ∫ ω, V (ω,p.2) ∂P :=
    (Measure.ae_prod_iff_ae_ae hg).mpr ((Measure.ae_ae_comm hg).mpr (fieldKernels_zero_section h))
  filter_upwards [(splitLast_mp ξ.intensity 0).quasiMeasurePreserving.ae he] with x hx
  change Y (S.symm (S x)) = _ at hx
  rw [S.symm_apply_apply] at hx
  simpa only [Y,S,splitLast_apply,Fin.last_zero] using! hx

end BJ2026
