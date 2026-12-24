module

public import BJ2026.Malliavin

/-!
# The divergence as the adjoint of the derivative

Lemma 7.1 in chaos coordinates. The domain is defined by duality on
all of dom D. Constants and individual chaos levels force the answer.
The converse is an identity of absolutely convergent scalar series.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SigmaFinite μ]
    {f g : Chaos μ} {h : MarkedChaos μ}

/-- Graph of the adjoint of the Malliavin derivative. -/
structure IsDivergence (h : MarkedChaos μ) (g : Chaos μ) : Prop where
  field : InMarkedChaos h
  value : InChaos g
  duality : ∀ f : Chaos μ, InDomD f → chaosPair f g = markedPair (mallD f) h

def InDomDiv (h : MarkedChaos μ) := ∃ g, IsDivergence h g

/-- The candidate coefficients, before any summability assertion. -/
def creation (h : MarkedChaos μ) : Chaos μ
  | 0 => 0
  | n+1 => sym (h n)

def creationSq (h : MarkedChaos μ) (n : ℕ) :=
  factorialWeight (n+1) * ‖sym (h n)‖ ^ 2

theorem symmetric_creation (h : MarkedChaos μ) (n : ℕ) : Symmetric (creation h n) := by
  cases n with
  | zero => intro σ; simp [creation]
  | succ n => exact symmetric_sym _

theorem creation_inChaos : InChaos (creation h) ↔ Summable (creationSq h) :=
  ⟨fun hg => (summable_nat_add_iff 1).mpr hg.summable,fun hs =>
    ⟨symmetric_creation h,(summable_nat_add_iff 1).mp hs⟩⟩

theorem IsDivergence.mean_zero (hd : IsDivergence h g) : g 0 = 0 := by
  have e := hd.duality _ (single_domD (g 0) (hd.value.symmetric 0))
  rw [pair_single,derivative_on_constant] at e
  simpa [factorialWeight,markedPair] using e

theorem IsDivergence.coefficient (hd : IsDivergence h g) (n : ℕ) :
    g (n+1) = sym (h n) := by
  let q := g (n+1) - sym (h n)
  have hq : Symmetric q := by
    intro σ
    unfold q
    rw [map_sub,hd.value.symmetric _ σ,
      symmetric_sym _ σ]
  have e := hd.duality _ (single_domD q hq)
  rw [pair_single,derivative_on_single,← inner_sym hq (h n)] at e
  have hq0 : ⟪q,q⟫ = 0 := by
    change ⟪q,g (n+1) - sym (h n)⟫ = 0
    rw [inner_sub_right,sub_eq_zero]
    exact mul_left_cancel₀ (factorialWeight_pos (n+1)).ne' e
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hq0)

theorem IsDivergence.eq_creation (hd : IsDivergence h g) : g = creation h := by
  funext j
  cases j with
  | zero => exact hd.mean_zero
  | succ n => exact hd.coefficient n

theorem IsDivergence.unique (hd : IsDivergence h g) (he : IsDivergence h f) : g = f :=
  hd.eq_creation.trans he.eq_creation.symm

theorem creation_duality (hg : InChaos (creation h)) (hf : InChaos f) :
    chaosPair f (creation h) = markedPair (mallD f) h := by
  rw [chaosPair,(hf.pair_summable hg).tsum_eq_zero_add]
  simp only [creation,inner_zero_right,mul_zero,zero_add,markedPair]
  apply tsum_congr
  intro n
  rw [mallD,real_inner_smul_left,inner_sym (hf.symmetric _),factorialWeight_succ]
  ring

theorem creation_divergence (hh : InMarkedChaos h) (hs : Summable (creationSq h)) :
    IsDivergence h (creation h) :=
  ⟨hh,creation_inChaos.mpr hs,fun _ hf => creation_duality (creation_inChaos.mpr hs) hf.toInChaos⟩

/-- Lemma 7.1. Both necessity and sufficiency for the true adjoint domain. -/
theorem divergenceChaos (hh : InMarkedChaos h) :
    InDomDiv h ↔ Summable (fun n => factorialWeight (n+1) * ‖sym (h n)‖ ^ 2) := by
  constructor
  · rintro ⟨g,hd⟩
    exact creation_inChaos.mp (hd.eq_creation ▸ hd.value : InChaos (creation h))
  · exact fun hs => ⟨creation h,creation_divergence hh hs⟩

theorem IsDivergence.last (hd : IsDivergence h g) (n : ℕ) :
    g (n+1) = lastAverage (h n) :=
  (hd.coefficient n).trans (sym_last (hd.field.symmetric n))

theorem IsDivergence.norm (hd : IsDivergence h g) :
    (∑' j, chaosSq g j) = ∑' n, creationSq h n := by
  rw [hd.value.summable.tsum_eq_zero_add,hd.eq_creation]
  simp [creationSq,chaosSq,creation]

end BJ2026
