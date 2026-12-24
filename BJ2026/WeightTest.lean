module

public import BJ2026.BoxTest

/-!
# Testing a locally integrable weight on a generating family

The weight need not be measurable for the smaller sigma field. This
avoids any assumption on predictable representatives of dual L² tests.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open MeasurableSpace
variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {F u : α → ℝ}

theorem simple_weight_zero (hf : Integrable F μ) (hu : Measurable u)
    (h : ∀ D, MeasurableSet D → (∫ p in u ⁻¹' D, F p ∂μ) = 0) (v : SimpleFunc ℝ ℝ) :
    Integrable (fun p => v (u p) * F p) μ ∧ (∫ p, v (u p) * F p ∂μ) = 0 := by
  induction v using SimpleFunc.induction with
  | @const c D hm =>
    have e : (fun p => (SimpleFunc.piecewise D hm (SimpleFunc.const ℝ c)
        (SimpleFunc.const ℝ 0)) (u p) * F p) = (u ⁻¹' D).indicator (fun p => c * F p) := by
      ext1 p
      simp only [SimpleFunc.coe_piecewise,SimpleFunc.coe_const,Function.const_apply,
        Set.piecewise,Set.indicator,mem_preimage]
      by_cases hx : u p ∈ D <;> simp [hx]
    rw [e,integral_indicator (hu hm),integral_const_mul,h D hm,mul_zero]
    exact ⟨(hf.const_mul c).indicator (hu hm),rfl⟩
  | add _ ha hb =>
    simp only [FunLike.coe_add,Pi.add_apply,add_mul]
    rw [integral_add ha.1 hb.1,ha.2,hb.2,add_zero]
    exact ⟨ha.1.add hb.1,rfl⟩

theorem weight_zero (hf : Integrable F μ) (hu : Measurable u)
    (h : ∀ D, MeasurableSet D → (∫ p in u ⁻¹' D, F p ∂μ) = 0)
    (hi : Integrable (fun p => u p * F p) μ) : (∫ p, u p * F p ∂μ) = 0 := by
  let v := SimpleFunc.approxOn (id : ℝ → ℝ) measurable_id Set.univ 0 (mem_univ _)
  have h₀ n := simple_weight_zero hf hu h (v n)
  have hl := tendsto_integral_of_dominated_convergence (F := fun n p => v n (u p) * F p)
    (f := fun p => u p * F p) (fun p => ‖u p * F p‖ + ‖u p * F p‖)
    (fun n => (h₀ n).1.aestronglyMeasurable) (hi.norm.add hi.norm)
    (fun n => ae_of_all _ fun p => by
      rw [norm_mul,norm_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right (SimpleFunc.norm_approxOn_zero_le measurable_id
        (mem_univ _) (u p) n) (norm_nonneg _))
    (ae_of_all _ fun p => (SimpleFunc.tendsto_approxOn measurable_id
      (mem_univ (0:ℝ)) (x := u p) (by simp)).mul_const (F p))
  simp only [fun n => (h₀ n).2] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

theorem local_weight_zero {C : Set (Set α)} {W : ℕ → Set α}
    (hgen : generateFrom C ≤ m) (hp : IsPiSystem C)
    (hW : ∀ n, W n ∈ C) (hw : Monotone W) (hc : ∀ᵐ p ∂μ, ∃ n, p ∈ W n)
    (ht : ∀ A ∈ C, IntegrableOn F A μ ∧ (∫ p in A, F p ∂μ) = 0)
    (hu : Measurable[generateFrom C] u) (hi : Integrable (fun p => u p * F p) μ) :
    (∫ p, u p * F p ∂μ) = 0 := by
  have hz (n) : (∫ p in W n, u p * F p ∂μ) = 0 := by
    apply weight_zero (ht _ (hW n)).1 (hu.mono hgen le_rfl) _ hi.integrableOn
    intro D hd
    refine setIntegral_zero_generated hgen rfl hp (ht _ (hW n)).1 (ht _ (hW n)).2
      (fun A ha => ?_) _ (hu hd)
    rw [Measure.restrict_restrict (hgen _ (measurableSet_generateFrom ha))]
    rcases (A ∩ W n).eq_empty_or_nonempty with h|h
    · simp [h]
    exact (ht _ (hp _ ha _ (hW n) h)).2
  have hl := tendsto_integral_of_dominated_convergence
    (F := fun n => (W n).indicator (fun p => u p * F p)) (f := fun p => u p * F p)
    (fun p => ‖u p * F p‖)
    (fun n => (hi.indicator (hgen _ (measurableSet_generateFrom (hW n)))).aestronglyMeasurable)
    hi.norm (fun n => ae_of_all _ fun p => norm_indicator_le_norm_self _ _)
    (hc.mono fun p ⟨j,hj⟩ => tendsto_const_nhds.congr'
      ((eventually_ge_atTop j).mono fun n hn => (indicator_of_mem (hw hn hj) _).symm))
  apply tendsto_nhds_unique hl
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  rw [integral_indicator (hgen _ (measurableSet_generateFrom (hW n))),hz]

end BJ2026
