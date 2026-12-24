module

public import BJ2026.Void
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Completeness on void events

The squared norms of the orthogonal terms add to the probability that
the region is empty. Equality in the projection identity proves L²
convergence to its indicator. The argument preserves past support.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology

theorem hasSum_from_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℕ → E} {X : E} (ho : ∀ i j, i ≠ j → ⟪a i,a j⟫ = 0)
    (hp : ∀ i, ⟪a i,X⟫ = ‖a i‖^2) (hs : HasSum (fun i => ‖a i‖^2) (‖X‖^2)) :
    HasSum a X := by
  have e (s : Finset ℕ) : ‖(∑ i ∈ s, a i) - X‖^2 = ‖X‖^2 - ∑ i ∈ s, ‖a i‖^2 := by
    have hn : ‖∑ i ∈ s, a i‖^2 = ∑ i ∈ s, ‖a i‖^2 := by
      rw [← real_inner_self_eq_norm_sq,sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum,Finset.sum_eq_single_of_mem i hi,real_inner_self_eq_norm_sq]
      exact fun j _ h => ho i j (Ne.symm h)
    rw [norm_sub_sq_real,hn,sum_inner]
    simp_rw [hp]
    ring
  have H : Tendsto (fun s : Finset ℕ => ‖(∑ i ∈ s, a i) - X‖^2) atTop (𝓝 0) := by
    simp_rw [e]
    have h := (tendsto_const_nhds (x := ‖X‖^2)).sub hs
    rw [sub_self] at h
    exact h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using! H.sqrt

namespace MarkCell
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {t : ℝ≥0} (D : MarkCell ξ)

theorem void_expansion : HasSum D.voidTerm D.voidVector := by
  apply hasSum_from_inner
  · intro n m h
    rw [voidTerm,voidTerm,real_inner_smul_left,real_inner_smul_right,
      multiple_orthogonal h,mul_zero,mul_zero]
  · intro n; rw [D.voidTerm_pair,D.voidTerm_norm]
  · simp_rw [D.voidTerm_norm,D.void_norm]
    have h : HasSum (fun n : ℕ => D.rate^n / factorialWeight n) (Real.exp D.rate) := by
      rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
      exact (NormedSpace.expSeries_div_summable _).hasSum
    have e : D.probZero^2 * Real.exp D.rate = D.probZero := by
      rw [sq,mul_assoc,probZero,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    have hs := h.mul_left (D.probZero^2)
    rw [e] at hs
    exact hs

theorem void_past (ht : ∀ a ∈ D.region, stamp a ≤ (t:ℝ)) : D.voidVector ∈ pastSpan ξ t := by
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto D.void_expansion
    (Eventually.of_forall fun _ => ?_)
  exact (pastSpan ξ t).sum_mem fun n _ => (pastSpan ξ t).smul_mem _ (D.power_past ht n)

theorem void_scalar : D.voidVector ∈ scalarSpace ξ := by
  refine (scalarSystem ξ).total_closed.mem_of_tendsto D.void_expansion
    (Eventually.of_forall fun _ => ?_)
  exact (scalarSpace ξ).sum_mem fun n _ =>
    (scalarSpace ξ).smul_mem _ ((scalarSystem ξ).synth_total n (D.powerKernel n))

end MarkCell

end BJ2026
