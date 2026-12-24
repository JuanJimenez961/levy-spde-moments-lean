module

public import BJ2026.PairSections

/-!
# Real product states and their two weak gradients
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

def productState (k k' : Space d → ℝ) (z : PairSpace d) := k z.1 * k' z.2

theorem productState_meas (hk : Measurable k) (hm : Measurable k') :
    Measurable (productState k k') :=
  (hk.comp measurable_fst).mul (hm.comp measurable_snd)

theorem productState_mem (hk : Measurable k) (hm : Measurable k')
    (hl : MemLp k 2 volume) (hl' : MemLp k' 2 volume) : MemLp (productState k k') 2 volume := by
  rw [memLp_two_iff_integrable_sq (productState_meas hk hm).aestronglyMeasurable,
    Measure.volume_eq_prod]
  simpa only [productState,mul_pow] using! hl.integrable_sq.mul_prod hl'.integrable_sq

theorem WeakPartial.mul_right (h : WeakPartial k i f) (r : ℝ) :
    WeakPartial (fun x => k x * r) i (fun x => f x * r) := by
  intro u
  simp only [complexify,Complex.ofReal_mul,← mul_assoc,integral_mul_const]
  have he := h u
  unfold complexify at he
  rw [he,neg_mul]

theorem productState_dx (H : RealH1 k D) (U : RealH1 k' D') (i : Fin d) :
    WeakDir (productState k k') (coordVec i,0) (productState (D i) k') :=
  weakDir_of_sections (productState_mem H.meas U.meas H.square U.square)
    (productState_mem (H.coord i) U.meas (H.grad i) U.square)
    (ae_of_all _ (fun y => (H.weak i).mul_right (k' y)))

theorem productState_swap (k k' : Space d → ℝ) :
    productState k k' ∘ Prod.swap = productState k' k :=
  funext fun _ => mul_comm _ _

theorem RealH1.product (H : RealH1 k D) (U : RealH1 k' D') :
    PairH1 (productState k k') (fun i => productState (D i) k')
      (fun i => productState k (D' i)) := by
  refine ⟨productState_meas H.meas U.meas,productState_mem H.meas U.meas H.square U.square,
    fun i => productState_meas (H.coord i) U.meas,fun i => productState_meas H.meas (U.coord i),
    fun i => productState_mem (H.coord i) U.meas (H.grad i) U.square,
    fun i => productState_mem H.meas (U.coord i) H.square (U.grad i),productState_dx H U,fun i => ?_⟩
  simpa only [productState_swap,Prod.swap_prod_mk] using! (productState_dx U H i).swap

def gradSq (D : Fin d → Space d → ℝ) (x : Space d) := ∑ i, (D i x)^2

theorem RealH1.gradSq_integrable (H : RealH1 k D) : Integrable (gradSq D) volume :=
  integrable_finsetSum _ (fun i _ => (H.grad i).integrable_sq)

theorem productState_norm (k k' : Space d → ℝ) :
    (∫ z, productState k k' z ^ 2) = (∫ x, k x ^ 2) * (∫ y, k' y ^ 2) := by
  simp_rw [productState,mul_pow]
  rw [Measure.volume_eq_prod]
  exact integral_prod_mul (fun x => k x ^ 2) (fun y => k' y ^ 2)

theorem productState_potential (f k k' : Space d → ℝ) :
    (∫ z : PairSpace d, f z.1 * productState k k' z ^ 2) =
      (∫ x, f x * k x ^ 2) * (∫ y, k' y ^ 2) := by
  simp_rw [productState,mul_pow,← mul_assoc]
  rw [Measure.volume_eq_prod]
  exact integral_prod_mul (fun x => f x * k x ^ 2) (fun y => k' y ^ 2)

theorem productState_kinetic (H : RealH1 k D) (U : RealH1 k' D') :
    (∫ z, pairGradSq (fun i => productState (D i) k') (fun i => productState k (D' i)) z) =
      (∫ x, gradSq D x) * (∫ y, k' y ^ 2) + (∫ x, k x ^ 2) * (∫ y, gradSq D' y) := by
  have he (z : PairSpace d) : pairGradSq (fun i => productState (D i) k')
      (fun i => productState k (D' i)) z =
      gradSq D z.1 * k' z.2 ^ 2 + k z.1 ^ 2 * gradSq D' z.2 := by
    simp only [pairGradSq,productState,gradSq,mul_pow,Finset.sum_add_distrib,
      Finset.sum_mul,Finset.mul_sum]
  simp_rw [he]
  rw [Measure.volume_eq_prod,integral_add (H.gradSq_integrable.mul_prod U.square.integrable_sq)
    (H.square.integrable_sq.mul_prod U.gradSq_integrable),
    integral_prod_mul (gradSq D) (fun y => k' y ^ 2),
    integral_prod_mul (fun x => k x ^ 2) (gradSq D')]

end BJ2026
