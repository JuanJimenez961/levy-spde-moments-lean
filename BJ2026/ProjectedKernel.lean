module

public import BJ2026.ProjectionLift

/-!
# Projection of the last marked integrand onto the preceding chaos
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n : ℕ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {η l : ℝ} {a : ST d}
    {Z : LevyIntegration.Field d Ω} {e : Equation}

theorem TimeBox.test_coeff (B : TimeBox ξ n) (v : Lp ℝ 2 P) :
    ⟪B.value,v⟫ = factorialWeight n * ⟪B.kernel,coefficient ξ n v⟫ := by
  rw [← multiple_box B]
  exact (scalarSystem ξ).adjoint (n := n)
    (symmetric_dense (symmetric_sym B.ordered)) v

theorem FieldBox.test_coeff (B : FieldBox ξ n) (v : Lp ℝ 2 (P.prod ξ.intensity)) :
    ⟪B.value,v⟫ = factorialWeight n * ⟪B.kernel,fieldCoefficient ξ n v⟫ := by
  rw [← markedMultiple_box B]
  exact (fieldSystem ξ).adjoint (n := n)
    (past_dense (past_partialSym B.ordered)) v

theorem field_coeff_of_test {v : Lp ℝ 2 (P.prod ξ.intensity)} {q : Tensor ξ.intensity (n+1)}
    (h : ∀ B : FieldBox ξ n, ⟪B.value,v⟫ = factorialWeight n * ⟪B.kernel,q⟫) :
    fieldCoefficient ξ n v = partialSym q := by
  have hv : PastSymmetric (fieldCoefficient ξ n v) := (inMarked_coeff ξ v).symmetric n
  have hp : PastSymmetric (fieldCoefficient ξ n v - partialSym q) := by
    intro σ hσ
    rw [map_sub,hv _ hσ,past_partialSym _ _ hσ]
  refine sub_eq_zero.mp (past_zero hp (fun B => ?_))
  rw [real_inner_comm,← inner_partialSym hp,real_inner_comm]
  change ⟪B.kernel,fieldCoefficient ξ n v - partialSym q⟫ = _
  rw [inner_sub_right,inner_partialSym (show PastSymmetric B.kernel from past_partialSym B.ordered),sub_eq_zero]
  exact mul_left_cancel₀ (factorialWeight_pos _).ne' ((B.test_coeff v).symm.trans (h B))

variable [IsSFiniteKernel G]

theorem marked_kernel_test (hw : ξ.White) (b : LinearData G κ)
    (η l : ℝ) (n : ℕ) (a : ST d) (B : FieldBox ξ n) :
    ⟪B.kernel,andersonKernel hw b η l (n+1) a⟫ =
      ∫ z, B.free.vector z * ∫ q, B.box.kernel q *
        nextField G κ l (orderedFn G κ η l n) a (q,z)
          ∂tensorMeasure ξ.intensity n ∂ξ.intensity := by
  have hf := nextField_mem hw b (orderedFn_meas G b.meas η l n)
    (orderedFn_bound hw b η l n) l a
  have he : andersonKernel hw b η l (n+1) a =
      (hf.comp_measurePreserving (splitLast_mp ξ.intensity n)).toLp _ := by
    apply MemLp.toLp_congr
    exact EventuallyEq.of_eq (orderedFn_succ _ _ _ _ _ _)
  rw [B.kernel_eq,he,regroup_inner hf,inner_sections hf]

/-- Projection at a point, for the unsymmetrized representative. -/
def HasKernel (ξ : Noise d P) (Z : LevyIntegration.Field d Ω) (n : ℕ)
    (F : ST d → Tensor ξ.intensity n) :=
  ∀ a, ∀ h : MemLp (pt Z a) 2 P, coefficient ξ n (h.toLp _) = sym (F a)

theorem HasKernel.test {F : ST d → Tensor ξ.intensity n}
    (h : HasKernel ξ Z n F) (hz : Regular ξ Z) (B : TimeBox ξ n) (u : ST d) :
    (∫ ω, B.value ω * Z (u,ω) ∂P) = factorialWeight n * ⟪B.kernel,F u⟫ := by
  have hm := hz.bound.mem hz.pred.measurable u
  exact (inner_raw hm B.value).symm.trans ((B.test_coeff _).trans (by
    rw [h u hm,inner_sym (show Symmetric B.kernel from symmetric_sym B.ordered)]))

theorem marked_coefficient (hw : ξ.White) (b : LinearData G κ)
    (hz : Regular ξ Z) (h : HasKernel ξ Z n (andersonKernel hw b η l n))
    (a : ST d) (hm : MemLp (nextField G κ l Z a) 2 (P.prod ξ.intensity)) :
    fieldCoefficient ξ n (hm.toLp _) = partialSym (andersonKernel hw b η l (n+1) a) := by
  let _ := ξ.isProbability
  apply field_coeff_of_test
  intro B
  rw [FieldBox.value,inner_sections,marked_kernel_test,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [next_pair b hz.pred.measurable hz.bound ξ a l B.box.value,
    next_pair b (orderedFn_meas G b.meas η l n) (orderedFn_bound hw b η l n)
      ξ a l B.box.kernel] with z hz₁ hz₂
  rw [hz₁,hz₂]
  have he (y : Space d) : (∫ ω, B.box.value ω * Z ((z.1.1,y),ω) ∂P) =
      factorialWeight n * ∫ q, B.box.kernel q * orderedFn G κ η l n ((z.1.1,y),q)
        ∂tensorMeasure ξ.intensity n := by
    rw [h.test hz B.box (z.1.1,y)]
    exact congrArg _ (inner_raw (orderedFn_mem hw b η l n _) B.box.kernel)
  simp_rw [he,mul_assoc (factorialWeight n),integral_const_mul]
  ring

end BJ2026
