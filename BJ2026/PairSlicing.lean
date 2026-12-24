module

public import BJ2026.PairValues

/-!
# The one-particle upper bound on the full relative-coordinate space
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

open LineDeriv
variable {D : Fin d → Space d → ℝ} {i : Fin d}

variable {K R U₁ U₂ : PairSpace d → ℝ} {A B : Fin d → PairSpace d → ℝ}
  {p p' : PairSpace d} {Φ : 𝓢(PairSpace d,ℂ)}

variable {D' : Fin d → Space d → ℝ} {k' : Space d → ℝ} {W₀ : PairSpace d → ℝ}

def pairBound (r : ℝ) (K : PairSpace d → ℝ) (A B : Fin d → PairSpace d → ℝ) (z : PairSpace d) :=
  r * K z ^ 2 + pairGradSq A B z / 2

theorem PairH1.grad_integrable (U : PairH1 K A B) :
    Integrable (pairGradSq A B) volume :=
  integrable_finsetSum _ (fun i _ =>
    (U.left i).integrable_sq.add (U.right i).integrable_sq)

theorem PairH1.bound_integrable (U : PairH1 K A B) (r : ℝ) :
    Integrable (pairBound r K A B) volume :=
  (U.square.integrable_sq.const_mul _).add (U.grad_integrable.div_const _)

theorem PairH1.integral_bound (U : PairH1 K A B) (r : ℝ) :
    (∫ z, pairBound r K A B z) = r * (∫ z, K z ^ 2) + (∫ z, pairGradSq A B z) / 2 := by
  unfold pairBound
  rw [integral_add (U.square.integrable_sq.const_mul r) (U.grad_integrable.div_const 2),
    integral_const_mul,integral_div]

theorem RealH1.section_upper (U : RealH1 k D) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hb : r ∈ upperBounds (energyValues f)) :
    (∫ x, f x * k x ^ 2) ≤ ∫ x, r * k x ^ 2 + gradSq D x / 2 := by
  obtain ⟨ψ,T⟩ := U.sobolev
  have h := (upper_energy f r).mp hb k ψ T
  rw [testMass_eq U.meas,testPotential_eq hf hn U.meas,U.dirichlet_eq T] at h
  rw [integral_add (U.square.integrable_sq.const_mul r) (U.gradSq_integrable.div_const 2),
    integral_const_mul,integral_div]
  exact h

theorem PairH1.slice_upper (U : PairH1 K A B) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hb : r ∈ upperBounds (energyValues f)) :
    ∀ᵐ y, (∫ x, f x * K (x,y) ^ 2) ≤ ∫ x, pairBound r K A B (x,y) := by
  have hi := U.bound_integrable r
  rw [Measure.volume_eq_prod] at hi
  filter_upwards [U.section_ae,hi.prod_left_ae] with y hy hiy
  apply (hy.section_upper hf hn hb).trans
  apply integral_mono ((hy.square.integrable_sq.const_mul r).add
    (hy.gradSq_integrable.div_const 2)) hiy
  intro x
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num : (0:ℝ) ≤ 2))
  exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)

/-- Finite potential energy on the product follows from its section bounds. -/
theorem PairH1.potential_upper (U : PairH1 K A B) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hp : ∀ k D, RealH1 k D → Integrable (fun x => f x * k x ^ 2) volume)
    (hb : r ∈ upperBounds (energyValues f)) :
    Integrable (fun z => f z.1 * K z ^ 2) volume ∧
      (∫ z, f z.1 * K z ^ 2) ≤ ∫ z, pairBound r K A B z := by
  have hi := U.bound_integrable r
  have hm : Measurable (fun z => f z.1 * K z ^ 2) :=
    (hf.comp measurable_fst).mul (U.meas.pow_const (2:ℕ))
  have ht := U.slice_upper hf hn hb
  rw [Measure.volume_eq_prod] at hi ⊢
  have h : Integrable (fun z => f z.1 * K z ^ 2) (volume.prod volume) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨U.section_ae.mono fun y hy => hp _ _ hy,?_⟩
    apply hi.integral_prod_right.mono_nonneg hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    · exact ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _
    filter_upwards [ht] with y hy
    simpa only [Real.norm_of_nonneg (mul_nonneg (hn _) (sq_nonneg _))] using! hy
  refine ⟨h,?_⟩
  rw [integral_prod_symm _ h,integral_prod_symm _ hi]
  exact integral_mono_ae h.integral_prod_right hi.integral_prod_right ht

theorem relative_upper (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hp : ∀ k D, RealH1 k D → Integrable (fun x => f x * k x ^ 2) volume)
    (hb : r ∈ upperBounds (energyValues f)) :
    r ∈ upperBounds (pairValues (fun z : PairSpace d => f z.1)) := by
  rintro _ ⟨K,A,B,U,hu,rfl⟩
  have hi := (U.potential_upper hf hn hp hb).2
  rw [U.integral_bound,hu,mul_one] at hi
  linarith

theorem relativeEnergy_eq (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hp : ∀ k D, RealH1 k D → Integrable (fun x => f x * k x ^ 2) volume)
    (hb : BddAbove (energyValues f)) :
    sSup (pairValues (fun z : PairSpace d => f z.1)) = variationalEnergy f := by
  have hu := isLUB_csSup (energyValues_nonempty f) hb
  exact IsLUB.csSup_eq ⟨relative_upper hf hn hp hu.1,
    fun _ hr => hu.2 (relative_lower hf hn hr)⟩ (pairValues_nonempty f)

end BJ2026
