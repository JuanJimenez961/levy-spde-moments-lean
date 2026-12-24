module

public import BJ2026.SimpleDivergence

/-!
# Agreement of the divergence and the compensated integral by closure

The elementary isometry extends uniquely. Its equality with the
library integral follows from mixed products and the exact second
moment. No pathwise version of a chaos series is needed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {R : MarkField d Ω} {I : Ω → ℝ}

abbrev predictableSpan (ξ : Noise d P) := closedSpan (MarkStep.input (ξ := ξ))

theorem stepGram (ξ : Noise d P) : Gram (MarkStep.input (ξ := ξ)) MarkStep.output 1 :=
  ⟨zero_lt_one,by intro i j; rw [one_mul,i.gram j]⟩

theorem skorohod_on_span {V : Lp ℝ 2 (P.prod ξ.intensity)} (hv : V ∈ predictableSpan ξ) :
    Skorohod ξ V ((stepGram ξ).realize V) := by
  let T := (stepGram ξ).realize
  have hf : V ∈ fieldSpace ξ := by
    refine Submodule.topologicalClosure_minimal _ ?_ (fieldSystem ξ).total_closed hv
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact i.skorohod.field)
  have hs : T V ∈ scalarSpace ξ := by
    refine span_map T (scalarSystem ξ).total_closed (fun i => ?_) hv
    rw [show T i.input = i.output from (stepGram ξ).realize_generator i]
    exact i.skorohod.value
  refine ⟨hf,hs,fun X hX => ?_⟩
  refine closedSpan_induction (p := fun W => ⟪X,T W⟫ = ⟪mallDerivative ξ X,W⟫) ?_ ?_ ?_ ?_ ?_ hv
  · intro i
    rw [show T i.input = i.output from (stepGram ξ).realize_generator i]
    exact i.skorohod.duality X hX
  · simp
  · intro a b ha hb; rw [map_add,inner_add_right,inner_add_right,ha,hb]
  · intro r a ha; rw [map_smul,real_inner_smul_right,real_inner_smul_right,ha]
  · exact isClosed_eq (continuous_const.inner T.continuous)
      (continuous_const.inner continuous_id)

theorem mark_isometry_eq (h : MarkSpace ξ R) (hi : ξ.CompensatedL2 R I)
    (hv : h.vec ∈ predictableSpan ξ) : (stepGram ξ).realize h.vec = hi.memLp_two.toLp I := by
  let Y := hi.memLp_two.toLp I
  let T := (stepGram ξ).realize
  have he : ⟪T h.vec,Y⟫ = ⟪h.vec,h.vec⟫ := by
    refine closedSpan_induction (p := fun V => ⟪T V,Y⟫ = ⟪V,h.vec⟫) ?_ ?_ ?_ ?_ ?_ hv
    · intro A
      rw [show T A.input = A.output from (stepGram ξ).realize_generator A,
        ← A.output_eq,← A.input_eq]
      exact h.inner hi A.test
    · simp
    · intro a b ha hb; rw [map_add,inner_add_left,inner_add_left,ha,hb]
    · intro r a ha; rw [map_smul,real_inner_smul_left,real_inner_smul_left,ha]
    · exact isClosed_eq (T.continuous.inner continuous_const)
        (continuous_id.inner continuous_const)
  have h₁ : ‖T h.vec‖^2 = ‖h.vec‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact ((stepGram ξ).realize_inner hv hv).trans
      ((one_mul _).trans (real_inner_self_eq_norm_sq _))
  have h₂ : ‖Y‖^2 = ‖h.vec‖^2 := h.norm hi
  have e : ‖T h.vec - Y‖^2 = 0 := by
    rw [norm_sub_sq_real,h₁,he,h₂,real_inner_self_eq_norm_sq]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp e))

theorem divergenceIto_of_span (h : MarkSpace ξ R) (hi : ξ.CompensatedL2 R I)
    (hv : h.vec ∈ predictableSpan ξ) :
    Skorohod ξ h.vec (hi.memLp_two.toLp I) := by
  rw [← mark_isometry_eq h hi hv]
  exact skorohod_on_span hv

end BJ2026
