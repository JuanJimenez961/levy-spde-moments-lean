module

public import BJ2026.TimeBox

/-!
# Multiple Poisson integral on elementary ordered kernels

The factorial in the isometry is recovered from disjoint time supports.
The result also covers the empty product.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SigmaFinite μ] {n : ℕ}

theorem ordered_inner {time : Z → ℝ} {f g : Tensor μ n}
    (hf : OrderedSupport time f) (hg : OrderedSupport time g) :
    factorialWeight n * ⟪sym f,sym g⟫ = ⟪f,g⟫ := by
  rw [inner_sym_sym,sym,real_inner_smul_right,inner_sum,
    Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [permute_one,mul_inv_cancel_left₀ (factorialWeight_pos n).ne']
  · exact fun _ _ he => hf.orthogonal hg he
  · simp

namespace TimeBox

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} (A B : TimeBox ξ n)

def rect := univ.pi (fun i => (A.cell i).region)

theorem rect_meas : MeasurableSet A.rect :=
  MeasurableSet.univ_pi fun i => (A.cell i).meas

theorem rect_finite : tensorMeasure ξ.intensity n A.rect ≠ ∞ := by
  rw [rect,tensorMeasure,Measure.pi_pi]
  exact ENNReal.prod_ne_top fun i _ => (A.cell i).finite

def ordered := indicatorConstLp 2 A.rect_meas A.rect_finite (1:ℝ)

def kernel := sym A.ordered

theorem support : OrderedSupport stamp A.ordered := by
  have h : ⇑A.ordered =ᵐ[tensorMeasure ξ.intensity n] A.rect.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [h] with x hx he
  have hm : x ∈ A.rect := by
    by_contra hn
    exact he (hx.trans (indicator_of_notMem hn _))
  intro i j hij
  exact (A.earlier i j hij _ (hm i (mem_univ _))).trans_lt
    ((A.cell j).future _ (hm j (mem_univ _)))

theorem ordered_gram : ⟪A.value,B.value⟫ = ⟪A.ordered,B.ordered⟫ := by
  rw [value,value,inner_toLp,counts_covariance,ordered,ordered,inner_indicator_pair]
  have hi : A.rect ∩ B.rect = univ.pi
      (fun i => (A.cell i).region ∩ (B.cell i).region) := by
    ext x
    simp [rect,Set.mem_pi,forall_and]
  rw [hi,tensorMeasure,Measure.pi_pi,ENNReal.toReal_prod]

theorem gram : ⟪A.value,B.value⟫ = factorialWeight n * ⟪A.kernel,B.kernel⟫ :=
  A.ordered_gram B |>.trans (ordered_inner A.support B.support).symm

end TimeBox

end BJ2026
