module

public import BJ2026.FrequencyTests

/-!
# A density argument on the product with a predictable measure
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {I : Type*} [mI : MeasurableSpace I] {ν : Measure I} {μ : Measure (Space d)}
    {U V : Lp ℂ 2 (ν.prod μ)} {F : I × Space d → ℂ}

open Metric
variable {D : Set (Space d)} {x u : Space d} {g : Space d → ℂ}

open MeasurableSpace
variable {C : Set (Set I)} {A : Set I}

/-- A generating family of predictable sets of finite measure. -/
structure FiniteCells (ν : Measure I) (C : Set (Set I)) : Prop where
  pi : IsPiSystem C
  gen : generateFrom C = mI
  spans : IsCountablySpanning C
  finite : ∀ A ∈ C, ν A ≠ ∞

theorem FiniteCells.meas (b : FiniteCells ν C) (ha : A ∈ C) : MeasurableSet A :=
  b.gen ▸ measurableSet_generateFrom ha

theorem complex_pi_zero {X : Type*} [m : MeasurableSpace X] {ρ : Measure X}
    {g : X → ℂ} {B : Set (Set X)} (hg : m = generateFrom B) (hp : IsPiSystem B)
    (hi : Integrable g ρ) (h₀ : (∫ x, g x ∂ρ) = 0)
    (ht : ∀ A ∈ B, (∫ x in A, g x ∂ρ) = 0) : g =ᵐ[ρ] 0 := by
  refine hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA hfin => ?_
  clear hfin
  induction A,hA using MeasurableSpace.induction_on_inter hg hp with
  | empty => simp
  | basic A h => exact ht A h
  | compl A h ih => rw [setIntegral_compl h hi,h₀,ih,sub_zero]
  | iUnion A hd ha ih =>
    rw [integral_iUnion ha hd hi.integrableOn]
    simp_rw [ih]
    exact tsum_zero

variable [SFinite ν] [SigmaFinite μ]

theorem FiniteCells.rectangle_zero (b : FiniteCells ν C)
    (hz : ∀ A ∈ C, (fun u => ∫ i in A, U (i,u) ∂ν) =ᵐ[μ] 0) (ha : A ∈ C)
    (hd : μ D ≠ ∞) : (∫ z in A ×ˢ D, U z ∂ν.prod μ) = 0 := by
  have hi := integrableOn_Lp_of_measure_ne_top U (s := A ×ˢ D)
    (by norm_num) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (b.finite _ ha) hd)
  rw [IntegrableOn,← Measure.prod_restrict] at hi
  rw [← Measure.prod_restrict,integral_prod_symm _ hi]
  exact (integral_congr_ae (ae_restrict_of_ae (hz A ha))).trans (integral_zero _ _)

theorem FiniteCells.restricted_zero (b : FiniteCells ν C)
    (hz : ∀ A ∈ C, (fun u => ∫ i in A, U (i,u) ∂ν) =ᵐ[μ] 0) (ha : A ∈ C)
    (hd : μ D ≠ ∞) : ⇑U =ᵐ[(ν.prod μ).restrict (A ×ˢ D)] 0 := by
  have hi := integrableOn_Lp_of_measure_ne_top U (s := A ×ˢ D)
    (by norm_num) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (b.finite _ ha) hd)
  have hg := generateFrom_prod_eq b.spans (isCountablySpanning_measurableSet (α := Space d))
  rw [b.gen,generateFrom_measurableSet] at hg
  refine complex_pi_zero hg (b.pi.prod isPiSystem_measurableSet) hi
    (b.rectangle_zero hz ha hd) ?_
  rintro _ ⟨T,hT,W,hW,rfl⟩
  rw [Measure.restrict_restrict ((b.meas hT).prod hW),prod_inter_prod]
  rcases (T ∩ A).eq_empty_or_nonempty with h|h
  · simp [h]
  exact b.rectangle_zero hz (b.pi _ hT _ ha h)
    (ne_top_of_le_ne_top hd (measure_mono inter_subset_right))

theorem FiniteCells.average_zero (b : FiniteCells ν C)
    (hz : ∀ A ∈ C, (fun u => ∫ i in A, U (i,u) ∂ν) =ᵐ[μ] 0) : U = 0 := by
  obtain ⟨A,ha,hU⟩ := b.spans
  have he (n k : ℕ) : ∀ᵐ z ∂ν.prod μ, z ∈ A n ×ˢ spanningSets μ k → U z = 0 :=
    (ae_restrict_iff' ((b.meas (ha n)).prod (measurableSet_spanningSets μ k))).mp
      (b.restricted_zero hz (ha n) (measure_spanningSets_lt_top μ k).ne)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (he n)),Lp.coeFn_zero
    (μ := ν.prod μ) (p := 2) (E := ℂ)] with z hz' h0
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show z.1 ∈ ⋃ n, A n by rw [hU]; exact mem_univ _)
  obtain ⟨k,hk⟩ := mem_iUnion.mp (show z.2 ∈ ⋃ k, spanningSets μ k by
    rw [iUnion_spanningSets]; exact mem_univ _)
  exact (hz' n k ⟨hn,hk⟩).trans h0.symm

end BJ2026
