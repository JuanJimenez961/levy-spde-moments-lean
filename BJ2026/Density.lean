module

public import BJ2026.BoxTest
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-!
# Density by testing rectangles on finite windows

This formulation also handles a completed sub-sigma-algebra. Only
almost-everywhere measurability is required for the L² random variable.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
open MeasurableSpace
variable {α : Type*} {m' m : MeasurableSpace α} {μ : Measure α}
    {f g : Lp ℝ 2 μ} {C : Set (Set α)}

/-- The predictable and Poisson applications have different underlying
sigma-algebras, but use the same density argument. -/
theorem l2_orthogonal_of_integrals (hm : m' ≤ m)
    (h : ∀ A, MeasurableSet[m'] A → μ A < ∞ → (∫ x in A, g x ∂μ) = 0)
    (hf : AEStronglyMeasurable[m'] f μ) : ⟪f,g⟫ = 0 := by
  refine Lp.induction_stronglyMeasurable hm (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    (fun Y => ⟪Y,g⟫ = 0) ?_ ?_ ?_ f hf
  · intro c A hA hμ
    change ⟪indicatorConstLp 2 (hm _ hA) hμ.ne c,g⟫ = 0
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ,h A hA hμ,inner_zero_right]
  · intro u v hu hv _ _ _ a b
    rw [inner_add_left,a,b,add_zero]
  · exact isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const

theorem l2_pi_test (hm : m' ≤ m) (hgen : m' = generateFrom C) (hp : IsPiSystem C)
    (hu : univ ∈ C) {W : ℕ → Set α} (hw : ∀ j, MeasurableSet (W j))
    (hfin : ∀ j, μ (W j) ≠ ∞) (hmono : Monotone W)
    (hcover : ∀ᵐ x ∂μ, ∃ j, x ∈ W j)
    (h : ∀ j, ∀ B ∈ C, (∫ x in B ∩ W j, g x ∂μ) = 0)
    (hf : AEStronglyMeasurable[m'] f μ) : ⟪f,g⟫ = 0 := by
  refine l2_orthogonal_of_integrals hm (fun A hA hμ => ?_) hf
  have he (j) : (∫ x in A ∩ W j, g x ∂μ) = 0 := by
    rw [← Measure.restrict_restrict (hm _ hA)]
    apply setIntegral_zero_generated hm hgen hp
      (integrableOn_Lp_of_measure_ne_top g (by norm_num) (hfin j)) _ _ _ hA
    · simpa using h j univ hu
    · intro B hB
      have hb : MeasurableSet[m'] B := by rw [hgen]; exact measurableSet_generateFrom hB
      rw [Measure.restrict_restrict (hm _ hb)]
      exact h j B hB
  have ha : (⋃ j, A ∩ W j) =ᵐ[μ] A := by
    filter_upwards [hcover] with x hx
    simp [← inter_iUnion,hx]
  have ht := tendsto_setIntegral_of_monotone (fun j => (hm _ hA).inter (hw j))
    (fun _ _ hle => inter_subset_inter_right _ (hmono hle))
    ((integrableOn_Lp_of_measure_ne_top g (by norm_num) hμ.ne).mono_set
      (iUnion_subset fun _ => inter_subset_left))
  rw [setIntegral_congr_set ha] at ht
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun j => (he j).symm)

theorem l2_pi_finite [IsFiniteMeasure μ] (hm : m' ≤ m)
    (hgen : m' = generateFrom C) (hp : IsPiSystem C) (hu : univ ∈ C)
    (h : ∀ B ∈ C, (∫ x in B, g x ∂μ) = 0)
    (hf : AEStronglyMeasurable[m'] f μ) : ⟪f,g⟫ = 0 :=
  l2_orthogonal_of_integrals hm (fun _ hB _ =>
    setIntegral_zero_generated hm hgen hp ((Lp.memLp g).integrable (by norm_num))
      (by simpa using h univ hu) h _ hB) hf

end BJ2026
