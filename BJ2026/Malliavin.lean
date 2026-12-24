module

public import BJ2026.Symmetrization

/-!
# The Malliavin derivative in Poisson chaos coordinates

The formulas use unnormalized multiple integrals. Coefficients are
identified up to intensity null sets. An admissible random field has one
distinguished argument, last, so its order n coefficient belongs to
L² of n+1 copies of the marked space. No point evaluation in L² is used.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SigmaFinite μ]

abbrev Chaos (μ : Measure Z) := ∀ n : ℕ, Tensor μ n
abbrev MarkedChaos (μ : Measure Z) := ∀ n : ℕ, Tensor μ (n+1)

def chaosSq (f : Chaos μ) (n : ℕ) := factorialWeight n * ‖f n‖ ^ 2
def markedSq (h : MarkedChaos μ) (n : ℕ) := factorialWeight n * ‖h n‖ ^ 2
def diffSq (f : Chaos μ) (n : ℕ) := (n:ℝ) * chaosSq f n

structure InChaos (f : Chaos μ) : Prop where
  symmetric : ∀ n, Symmetric (f n)
  summable : Summable (chaosSq f)

structure InMarkedChaos (h : MarkedChaos μ) : Prop where
  symmetric : ∀ n, PastSymmetric (h n)
  summable : Summable (markedSq h)

structure InDomD (f : Chaos μ) : Prop extends InChaos f where
  derivative : Summable (diffSq f)

/-- In degree n the derivative is (n+1) times the next kernel, with
the last argument distinguished. -/
def mallD (f : Chaos μ) : MarkedChaos μ := fun n => (n+1:ℝ) • f (n+1)

def chaosPair (f g : Chaos μ) := ∑' n, factorialWeight n * ⟪f n, g n⟫
def markedPair (h k : MarkedChaos μ) := ∑' n, factorialWeight n * ⟪h n, k n⟫

variable {f g : Chaos μ} {h k : MarkedChaos μ}

omit [SigmaFinite μ] in
theorem mallD_sq (f : Chaos μ) (n : ℕ) :
    markedSq (mallD f) n = diffSq f (n+1) := by
  simp only [markedSq,mallD,diffSq,chaosSq,factorialWeight_succ,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ n+1), Nat.cast_add,Nat.cast_one]
  ring

/-- Exact domain equivalence for the unbounded derivative. -/
theorem mallD_domain (hf : InChaos f) : InDomD f ↔ InMarkedChaos (mallD f) := by
  have e : Summable (markedSq (mallD f)) ↔ Summable (diffSq f) := by
    rw [show markedSq (mallD f) = fun n => diffSq f (n+1) from funext (mallD_sq f)]
    exact summable_nat_add_iff 1
  refine ⟨fun hd => ⟨?_,e.mpr hd.derivative⟩, fun hh => ⟨hf,e.mp hh.summable⟩⟩
  intro n σ _
  rw [mallD,map_smul,hf.symmetric _ σ]

theorem mallD_norm (hf : InDomD f) :
    (∑' n, markedSq (mallD f) n) = ∑' n, diffSq f n := by
  simp_rw [mallD_sq]
  rw [hf.derivative.tsum_eq_zero_add]
  simp [diffSq]

theorem weighted_inner_summable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] (a b : ∀ n, E n)
    (ha : Summable (fun n => factorialWeight n * ‖a n‖ ^ 2))
    (hb : Summable (fun n => factorialWeight n * ‖b n‖ ^ 2)) :
    Summable (fun n => factorialWeight n * ⟪a n, b n⟫) := by
  refine (ha.add hb).of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (factorialWeight_pos n),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (factorialWeight_pos n).le
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖a n‖ - ‖b n‖),sq_nonneg ‖a n‖,sq_nonneg ‖b n‖]

theorem InChaos.pair_summable (hf : InChaos f) (hg : InChaos g) :
    Summable (fun n => factorialWeight n * ⟪f n, g n⟫) :=
  weighted_inner_summable f g hf.summable hg.summable

theorem InMarkedChaos.pair_summable (hh : InMarkedChaos h) (hk : InMarkedChaos k) :
    Summable (fun n => factorialWeight n * ⟪h n, k n⟫) :=
  weighted_inner_summable h k hh.summable hk.summable

theorem single_domD {n : ℕ} (q : Tensor μ n) (hq : Symmetric q) :
    InDomD (μ := μ) (Pi.single n q) := by
  constructor
  · constructor
    · intro j
      by_cases e : j = n
      · subst j
        simpa only [Pi.single_eq_same] using hq
      · intro σ
        simp [Pi.single_eq_of_ne e]
    · apply summable_of_ne_finset_zero (s := {n})
      intro j hj
      simp only [Finset.mem_singleton] at hj
      simp [chaosSq, Pi.single_eq_of_ne hj]
  · apply summable_of_ne_finset_zero (s := {n})
    intro j hj
    simp only [Finset.mem_singleton] at hj
    simp [diffSq, chaosSq, Pi.single_eq_of_ne hj]

omit [SigmaFinite μ]

theorem derivative_on_single {n : ℕ} (q : Tensor μ (n+1)) (h : MarkedChaos μ) :
    markedPair (mallD (Pi.single (n+1) q)) h = factorialWeight (n+1) * ⟪q, h n⟫ := by
  rw [markedPair,tsum_eq_single n]
  · rw [mallD,Pi.single_eq_same,real_inner_smul_left,factorialWeight_succ]
    ring
  · intro j hj
    simp [mallD,Pi.single_eq_of_ne (show j+1 ≠ n+1 by omega)]

theorem derivative_on_constant (q : Tensor μ 0) : mallD (Pi.single 0 q) = 0 := by
  funext j
  simp [mallD]

theorem pair_single {n : ℕ} (q : Tensor μ n) (g : Chaos μ) :
    chaosPair (Pi.single n q) g = factorialWeight n * ⟪q, g n⟫ := by
  rw [chaosPair,tsum_eq_single n,Pi.single_eq_same]
  intro j hj
  simp [Pi.single_eq_of_ne hj]

end BJ2026
