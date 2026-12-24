module

public import BJ2026.PoissonDerivative

/-!
# Finite Poisson expansions in the domain of the Malliavin derivative
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {X Y : Lp ℝ 2 P} {V : Lp ℝ 2 (P.prod ξ.intensity)} {j : ℕ}

/-- The constant term and the first j multiple integrals of X. -/
def chaosPartial (ξ : Noise d P) (X : Lp ℝ 2 P) (j : ℕ) :=
  ∑ n ∈ Finset.range (j+1), multiple ξ n (scalarKernels ξ X n)

theorem chaosPartial_tendsto (hx : X ∈ scalarSpace ξ) :
    Tendsto (chaosPartial ξ X) atTop (𝓝 X) :=
  (poisson_expansion hx).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem chaosPartial_mem (ξ : Noise d P) (X : Lp ℝ 2 P) (j : ℕ) :
    chaosPartial ξ X j ∈ scalarSpace ξ ∧
    ∀ n, scalarKernels ξ (chaosPartial ξ X j) n =
      if n ≤ j then scalarKernels ξ X n else 0 := by
  let f : Chaos ξ.intensity := fun n => if n ≤ j then scalarKernels ξ X n else 0
  have hf : InChaos f := by
    constructor
    · intro n σ
      by_cases hn : n ≤ j
      · simp only [f,ite_eq_left hn,(inChaos_coeff ξ X).symmetric n σ]
      · simp [f,hn]
    · apply summable_of_ne_finset_zero (s := Finset.range (j+1))
      intro n hn
      have h : ¬ n ≤ j := by simpa using hn
      simp [chaosSq,f,h]
  have eq : chaosPartial ξ X j = expand ξ f := by
    rw [chaosPartial,expand,tsum_eq_sum (s := Finset.range (j+1))]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [show f n = scalarKernels ξ X n from ite_eq_left
        (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
    · intro n hn
      have h : ¬ n ≤ j := by simpa using hn
      simp [f,h]
  rw [eq,kernels_expand hf]
  exact ⟨expand_mem hf,fun _ => rfl⟩

/-- Formula (7.4) on a finite expansion includes the case of a constant. -/
theorem derivative_finite (hx : X ∈ scalarSpace ξ)
    (hz : ∀ n, j < n → scalarKernels ξ X n = 0) :
    MalliavinDomain ξ X ∧ mallDerivative ξ X =
      ∑ n ∈ Finset.range j, (n+1:ℝ) • markedMultiple ξ n (scalarKernels ξ X (n+1)) := by
  have h : HasSum (fun n : ℕ => (n+1:ℝ) • markedMultiple ξ n (scalarKernels ξ X (n+1)))
      (∑ n ∈ Finset.range j, (n+1:ℝ) • markedMultiple ξ n (scalarKernels ξ X (n+1))) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    have hj := Nat.le_of_not_gt (mt Finset.mem_range.mpr hn)
    rw [hz _ (Nat.lt_succ_of_le hj),map_zero,smul_zero]
  have H := (derivative_domain_iff hx).mpr h.summable
  exact ⟨H,H.hasSum.unique h⟩

theorem chaosPartial_derivative (ξ : Noise d P) (X : Lp ℝ 2 P) (j : ℕ) :
    MalliavinDomain ξ (chaosPartial ξ X j) ∧
    mallDerivative ξ (chaosPartial ξ X j) =
      ∑ n ∈ Finset.range j, (n+1:ℝ) • markedMultiple ξ n (scalarKernels ξ X (n+1)) := by
  obtain ⟨hx,he⟩ := chaosPartial_mem ξ X j
  have hz (n : ℕ) (hn : j < n) : scalarKernels ξ (chaosPartial ξ X j) n = 0 := by
    rw [he,ite_eq_right (not_le.mpr hn)]
  obtain ⟨hd,hf⟩ := derivative_finite hx hz
  refine ⟨hd,hf.trans (Finset.sum_congr rfl ?_)⟩
  intro n hn
  rw [he,ite_eq_left (Nat.succ_le_of_lt (Finset.mem_range.mp hn))]

/-- The derivative is densely defined in the noise-generated L² space. -/
theorem derivative_dense (ξ : Noise d P) :
    closure {X | MalliavinDomain ξ X} = (scalarSpace ξ : Set (Lp ℝ 2 P)) := by
  refine Set.Subset.antisymm (closure_minimal (fun _ hx => hx.mem) (scalarSystem ξ).total_closed) ?_
  intro X hx
  exact mem_closure_of_tendsto (chaosPartial_tendsto hx)
    (Eventually.of_forall fun j => (chaosPartial_derivative ξ X j).1)

/-- The truncations approximate both F and DF in their respective L² spaces. -/
theorem MalliavinDomain.core (h : MalliavinDomain ξ X) :
    Tendsto (chaosPartial ξ X) atTop (𝓝 X) ∧
    Tendsto (fun j => mallDerivative ξ (chaosPartial ξ X j)) atTop (𝓝 (mallDerivative ξ X)) := by
  refine ⟨chaosPartial_tendsto h.mem,?_⟩
  simp_rw [(chaosPartial_derivative ξ X _).2]
  exact h.hasSum.tendsto_sum_nat

/-- Adjoint duality on finite chaos sums suffices. -/
theorem skorohod_iff_partial (hv : V ∈ fieldSpace ξ) (hy : Y ∈ scalarSpace ξ) :
    Skorohod ξ V Y ↔ ∀ (X : Lp ℝ 2 P) (j : ℕ),
      ⟪chaosPartial ξ X j,Y⟫ = ⟪mallDerivative ξ (chaosPartial ξ X j),V⟫ := by
  refine ⟨fun h X j => h.duality _ (chaosPartial_derivative ξ X j).1,fun e =>
    ⟨hv,hy,fun X h => ?_⟩⟩
  exact tendsto_nhds_unique_of_eventuallyEq (h.core.1.inner tendsto_const_nhds)
    (h.core.2.inner tendsto_const_nhds) (Eventually.of_forall (e X))

end BJ2026
