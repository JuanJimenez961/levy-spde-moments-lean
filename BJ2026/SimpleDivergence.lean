module

public import BJ2026.PoissonDerivative

/-!
# Lemma 7.2 for ordered products of counts

The new mark lies after every random argument. Integrating the field
therefore appends a single count to the ordered product, with no
additional multiplicity.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n : ℕ}

theorem single_scalar {q : Tensor ξ.intensity n} (hq : Symmetric q) :
    scalarKernels ξ (multiple ξ n q) = Pi.single n q := by
  funext j
  by_cases hj : j = n
  · subst j
    rw [Pi.single_eq_same]
    exact (scalarSystem ξ).coeff_synth (n := n) (symmetric_dense hq)
  · rw [Pi.single_eq_of_ne hj]
    exact (scalarSystem ξ).coeff_other hj q

theorem single_field {q : Tensor ξ.intensity (n+1)} (hq : PastSymmetric q) :
    fieldKernels ξ (markedMultiple ξ n q) = Pi.single n q := by
  funext j
  by_cases hj : j = n
  · subst j
    rw [Pi.single_eq_same]
    exact (fieldSystem ξ).coeff_synth (n := n) (past_dense hq)
  · rw [Pi.single_eq_of_ne hj]
    exact (fieldSystem ξ).coeff_other hj q

theorem creation_single (q : Tensor ξ.intensity (n+1)) :
    creation (μ := ξ.intensity) (Pi.single n q) = Pi.single (n+1) (sym q) := by
  funext j
  cases j with
  | zero => simp [creation]
  | succ j =>
    by_cases hj : j = n
    · subst j
      rw [creation,Pi.single_eq_same,Pi.single_eq_same]
    · simp [creation,sym,Pi.single_eq_of_ne hj,Pi.single_eq_of_ne (show j+1 ≠ n+1 by omega)]

theorem divergence_multiple {q : Tensor ξ.intensity (n+1)} (hq : PastSymmetric q) :
    Skorohod ξ (markedMultiple ξ n q) (multiple ξ (n+1) (sym q)) := by
  have h : scalarKernels ξ (multiple ξ (n+1) (sym q)) =
      creation (fieldKernels ξ (markedMultiple ξ n q)) := by
    rw [single_scalar (symmetric_sym q),single_field hq,creation_single]
  have hs := inChaos_coeff ξ (multiple ξ (n+1) (sym q))
  rw [h] at hs
  apply skorohod_of_kernels ((fieldSystem ξ).synth_total n q)
    ((scalarSystem ξ).synth_total (n+1) (sym q))
  change IsDivergence (fieldKernels ξ (markedMultiple ξ n q))
    (scalarKernels ξ (multiple ξ (n+1) (sym q)))
  rw [h]
  exact creation_divergence (inMarked_coeff _ _) (creation_inChaos.mp hs)

structure MarkStep (ξ : Noise d P) where
  degree : ℕ
  history : TimeBox ξ degree
  cell : MarkCell ξ
  before : history.Before cell.start

namespace MarkStep
variable (A : MarkStep ξ)

def split : FieldBox ξ A.degree := ⟨A.history,A.cell⟩
def joined := A.history.snoc A.cell A.before
def input := A.split.value
def output := A.joined.value
def field := A.cell.test A.history.counts

theorem test : MarkTest ξ A.field :=
  A.cell.test_domain (TimeBox.counts_past A.before) A.history.counts_mem

theorem input_eq : A.test.vec = A.input :=
  A.cell.test_vec (TimeBox.counts_past A.before) A.history.counts_mem

theorem output_eq : A.test.compensated.memLp_two.toLp _ = A.output :=
  MemLp.toLp_congr A.test.compensated.memLp_two A.joined.counts_mem (EventuallyEq.of_eq ((A.cell.centered _).trans
    (A.history.counts_snoc A.cell A.before).symm))

theorem sym_eq : sym A.split.kernel = A.joined.kernel := by
  rw [FieldBox.kernel,sym_partialSym]
  rfl

theorem skorohod : Skorohod ξ A.input A.output := by
  have h := divergence_multiple (ξ := ξ) (past_partialSym A.split.ordered)
  change Skorohod ξ (markedMultiple ξ A.degree A.split.kernel)
    (multiple ξ (A.degree+1) (sym A.split.kernel)) at h
  rw [A.sym_eq,multiple_box,markedMultiple_box] at h
  exact h

theorem gram (B : MarkStep ξ) : ⟪A.output,B.output⟫ = ⟪A.input,B.input⟫ := by
  rw [← A.output_eq,← B.output_eq,← A.input_eq,← B.input_eq]
  exact B.test.toMarkSpace.inner B.test.compensated A.test

end MarkStep

end BJ2026
