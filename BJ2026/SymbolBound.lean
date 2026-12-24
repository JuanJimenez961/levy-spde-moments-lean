module

public import BJ2026.Convolver

/-!
# Polynomial bounds for a continuous Schwartz operator on translated tests
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {d : ℕ} {g h : Space d → ℂ} {κ : Space d → ℝ}
    {G S : 𝓢'(Space d,ℂ)} {φ ψ : 𝓢(Space d,ℂ)} {x y : Space d} {s t : ℝ}

open Metric
variable {A M : TestOperator d}

def shiftCost (φ : 𝓢(Space d,ℂ)) (i : ℕ × ℕ) :=
  2 ^ i.1 * ((Finset.Iic i).sup (fun j => SchwartzMap.seminorm ℂ j.1 j.2)) φ

theorem shiftCost_nonneg (φ : 𝓢(Space d,ℂ)) (i : ℕ × ℕ) : 0 ≤ shiftCost φ i :=
  mul_nonneg (by positivity) (apply_nonneg _ _)

theorem shift_seminorm_le (φ : 𝓢(Space d,ℂ)) (i : ℕ × ℕ) (x : Space d) :
    SchwartzMap.seminorm ℂ i.1 i.2 (compSubConstCLM ℂ x φ) ≤
      shiftCost φ i * (1+‖x‖)^i.1 := by
  refine seminorm_le_bound ℂ _ _ _ (mul_nonneg (shiftCost_nonneg φ i) (by positivity)) fun y => ?_
  rw [show ⇑(compSubConstCLM ℂ x φ) = (fun z => φ (z-x)) from rfl,
    iteratedFDeriv_comp_sub,mul_comm (shiftCost φ i)]
  have he : y-x ∈ closedBall y ‖x‖ := by simp [mem_closedBall]
  refine (mul_le_mul_of_nonneg_right (weight_distant i.1 he) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (one_add_le_sup_seminorm_apply (𝕜 := ℂ)
    (m := i) le_rfl le_rfl φ (y-x)) (by positivity)

theorem operator_shift_bound (M : TestOperator d) (φ : 𝓢(Space d,ℂ)) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), ∀ x,
      SchwartzMap.seminorm ℂ 0 n (M (compSubConstCLM ℂ x φ)) ≤ C * (1+‖x‖)^k := by
  let q := (SchwartzMap.seminorm ℂ 0 n).comp M.toLinearMap
  have hq : Continuous ⇑q :=
    ((schwartz_withSeminorms ℂ (Space d) ℂ).continuous_seminorm (0,n)).comp M.continuous
  obtain ⟨s,C,_,h⟩ := Seminorm.bound_sum_of_continuous
    (schwartz_withSeminorms ℂ (Space d) ℂ) q hq
  refine ⟨s.sup Prod.fst, C * (∑ i ∈ s, shiftCost φ i),fun x => ?_⟩
  refine (h (compSubConstCLM ℂ x φ)).trans ?_
  rw [smul_apply,_root_.sum_apply,mul_assoc,Finset.sum_mul,NNReal.smul_def,smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) C.coe_nonneg
  exact (shift_seminorm_le φ i x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (Finset.le_sup hi))
      (shiftCost_nonneg φ i))

theorem cutoff_test (d : ℕ) :
    ∃ φ : 𝓢(Space d,ℂ), ∀ x, ‖x‖ < 1 → φ x = 1 := by
  obtain ⟨b,φ,he,_,hb⟩ := real_cutoff (isBounded_ball (x := (0:Space d)) (r := 1))
  refine ⟨φ,fun x hx => ?_⟩
  rw [he,complexify,hb _ (mem_ball_zero_iff.mpr hx),Complex.ofReal_one]

theorem ActsByConvolution.multiplier (hA : ActsByConvolution G A) :
    ∃ g : Space d → ℂ, g.HasTemperateGrowth ∧
      ∀ (φ : 𝓢(Space d,ℂ)) (x : Space d), symbolOperator A φ x = g x * φ x := by
  obtain ⟨b,hb⟩ := cutoff_test d
  let M := symbolOperator A
  let g (x : Space d) := M (compSubConstCLM ℂ x b) x
  have hM (φ : 𝓢(Space d,ℂ)) (x : Space d) : M φ x = g x * φ x := by
    have h := hA.diagonal (compSubConstCLM ℂ x b) φ x
    rw [compSubConstCLM_apply,sub_self,hb _ (by simp),one_mul,mul_comm (φ x)] at h
    exact h
  have he (x : Space d) : g =ᶠ[𝓝 x] ⇑(M (compSubConstCLM ℂ x b)) := by
    filter_upwards [ball_mem_nhds x zero_lt_one] with y hy
    rw [hM,compSubConstCLM_apply,hb _ (by rwa [← dist_eq_norm]),mul_one]
  refine ⟨g,⟨?_,fun n => ?_⟩,hM⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ((M (compSubConstCLM ℂ x b)).smooth _).contDiffAt.congr_of_eventuallyEq (he x)
  obtain ⟨k,C,hC⟩ := operator_shift_bound M b n
  refine ⟨k,C,fun x => ?_⟩
  rw [((he x).iteratedFDeriv ℝ n).eq_of_nhds]
  exact (norm_iteratedFDeriv_le_seminorm ℂ _ n x).trans (hC x)

end BJ2026
